//! Region mode: the agent may change any code in the package; we find where the change can be
//! observed (its boundary) and require each observable function to keep a contract that was
//! proved on the ORIGINAL code.
//!
//! Three copies of the package are involved:
//! * pristine (P): the user's code, untouched;
//! * lifted (L): P plus Verus specs and proofs; its erased code equals P's (the erasure check);
//! * candidate (K): L after the agent's edits, specs included.
//!
//! `check` compares the erased code of L and K item by item:
//! * changed set C: fns whose erased code differs, plus added and removed fns, plus fns that use
//!   a changed non-fn item (type, const, static, impl header);
//! * exposed set E: fns in C that existed before and that unchanged code can observe: `pub` fns,
//!   trait impl methods, and fns whose name appears in any fn/const/static outside C (name-based
//!   and conservative: an unrelated fn with the same name counts as a caller);
//! * every fn in E must have, in L, an exec contract (inside `verus!`) whose ensures pins every
//!   output, and K must carry exactly the same signature, requires and ensures, with every spec
//!   fn they reference (transitively) unchanged. Verus then proves K (separately), so each
//!   exposed fn computes exactly what the original computed.
//!
//! `splice` turns K into a plain-Rust patch of P: each changed item of P is replaced by K's
//! erased item, removed items are deleted, added items are inserted.

use crate::krate::{expand, items_map, Normalize};
use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;
use syn::spanned::Spanned;
use syn::visit_mut::VisitMut;

// ------------------------------------------------------------------ erased items with metadata

#[derive(Clone, Debug)]
struct Entry {
    key: String,
    kind: String,
    name: String,
    /// Self type (last path segment, no generics) for impl items.
    owner: Option<String>,
    trait_impl: bool,
    /// Visible outside the crate (`pub` exactly; `pub(crate)` callers are found by the graph).
    public: bool,
    /// Struct with at least one `pub` field (its layout is part of the API when the struct is pub).
    pub_fields: bool,
    /// Erased signature (fns) for the "signature unchanged" rule.
    sig: String,
    /// Every identifier in the item's tokens: who it may call or use (conservative).
    idents: BTreeSet<String>,
    /// The impl header key, for impl items.
    header: Option<String>,
    /// Field names (structs, unions) and variant names (enums).
    members: Vec<String>,
}

fn idents_of(ts: TokenStream, out: &mut BTreeSet<String>) {
    for t in ts {
        match t {
            TokenTree::Ident(i) => {
                out.insert(i.to_string());
            }
            TokenTree::Group(g) => idents_of(g.stream(), out),
            _ => {}
        }
    }
}

fn is_pub(v: &syn::Visibility) -> bool {
    matches!(v, syn::Visibility::Public(_))
}

fn last_seg(ty: &syn::Type) -> String {
    let s = ty.to_token_stream().to_string().replace(' ', "");
    let s = s.split('<').next().unwrap_or(&s).to_string();
    s.rsplit("::").next().unwrap_or(&s).trim_start_matches('&').to_string()
}

fn impl_head(im: &syn::ItemImpl) -> String {
    let mut im = im.clone();
    Normalize.visit_item_impl_mut(&mut im);
    let self_ty = im.self_ty.to_token_stream().to_string();
    let tr = im.trait_.as_ref().map(|(_, p, _)| p.to_token_stream().to_string());
    let generics = im.generics.to_token_stream().to_string();
    match &tr {
        Some(t) => format!("impl{generics} {t} for {self_ty}"),
        None => format!("impl{generics} {self_ty}"),
    }
}

fn item_kind_name(it: &syn::Item) -> Option<(&'static str, String)> {
    Some(match it {
        syn::Item::Fn(f) => ("fn", f.sig.ident.to_string()),
        syn::Item::Const(c) => ("const", c.ident.to_string()),
        syn::Item::Static(s) => ("static", s.ident.to_string()),
        syn::Item::Struct(s) => ("struct", s.ident.to_string()),
        syn::Item::Enum(e) => ("enum", e.ident.to_string()),
        syn::Item::Union(u) => ("union", u.ident.to_string()),
        syn::Item::Type(t) => ("type", t.ident.to_string()),
        syn::Item::Trait(t) => ("trait", t.ident.to_string()),
        _ => return None,
    })
}

fn item_vis(it: &syn::Item) -> bool {
    match it {
        syn::Item::Fn(f) => is_pub(&f.vis),
        syn::Item::Const(c) => is_pub(&c.vis),
        syn::Item::Static(s) => is_pub(&s.vis),
        syn::Item::Struct(s) => is_pub(&s.vis),
        syn::Item::Enum(e) => is_pub(&e.vis),
        syn::Item::Union(u) => is_pub(&u.vis),
        syn::Item::Type(t) => is_pub(&t.vis),
        syn::Item::Trait(t) => is_pub(&t.vis),
        _ => false,
    }
}

fn fn_sig(sig: &syn::Signature) -> String {
    let mut s = sig.clone();
    // parameter patterns (`mut x` vs `x`) are not part of the interface
    for a in s.inputs.iter_mut() {
        if let syn::FnArg::Typed(pt) = a {
            if let syn::Pat::Ident(pi) = &mut *pt.pat {
                pi.mutability = None;
            }
        }
    }
    s.to_token_stream().to_string()
}

/// Entries keyed like `krate::items_map` (so the two line up).
fn entries(items: &[syn::Item], path: &str, out: &mut BTreeMap<String, Entry>) {
    for it in items {
        match it {
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    entries(inner, &format!("{path}{}::", m.ident), out);
                }
            }
            syn::Item::Impl(im) => {
                let head = impl_head(im);
                let hk = format!("{path}{head} {{header}}");
                let owner = last_seg(&im.self_ty);
                let trait_impl = im.trait_.is_some();
                let mut ids = BTreeSet::new();
                let mut hdr = im.clone();
                hdr.items.clear();
                idents_of(hdr.to_token_stream(), &mut ids);
                out.entry(hk.clone()).or_insert(Entry {
                    key: hk.clone(),
                    kind: "impl".into(),
                    name: owner.clone(),
                    owner: Some(owner.clone()),
                    trait_impl,
                    public: false,
                    pub_fields: false,
                    sig: String::new(),
                    idents: ids,
                    header: None,
                    members: vec![],
                });
                for ii in &im.items {
                    let (k, n, public, sig) = match ii {
                        syn::ImplItem::Fn(f) => ("fn", f.sig.ident.to_string(), is_pub(&f.vis), fn_sig(&f.sig)),
                        syn::ImplItem::Const(c) => ("const", c.ident.to_string(), is_pub(&c.vis), String::new()),
                        syn::ImplItem::Type(t) => ("type", t.ident.to_string(), is_pub(&t.vis), String::new()),
                        _ => continue,
                    };
                    let mut ids = BTreeSet::new();
                    idents_of(ii.to_token_stream(), &mut ids);
                    let key = format!("{path}{head} {k} {n}");
                    out.insert(
                        key.clone(),
                        Entry { key, kind: k.into(), name: n, owner: Some(owner.clone()), trait_impl, public, pub_fields: false, sig, idents: ids, header: Some(hk.clone()), members: vec![] },
                    );
                }
            }
            other => {
                let Some((kind, name)) = item_kind_name(other) else { continue };
                let mut ids = BTreeSet::new();
                idents_of(other.to_token_stream(), &mut ids);
                let pub_fields = match other {
                    syn::Item::Struct(s) => s.fields.iter().any(|f| is_pub(&f.vis)),
                    _ => false,
                };
                let sig = match other {
                    syn::Item::Fn(f) => fn_sig(&f.sig),
                    _ => String::new(),
                };
                let members: Vec<String> = match other {
                    syn::Item::Struct(s) => s.fields.iter().filter_map(|f| f.ident.as_ref().map(|i| i.to_string())).collect(),
                    syn::Item::Union(u) => u.fields.named.iter().filter_map(|f| f.ident.as_ref().map(|i| i.to_string())).collect(),
                    syn::Item::Enum(e) => e.variants.iter().map(|v| v.ident.to_string()).collect(),
                    _ => vec![],
                };
                let key = format!("{path}{kind} {name}");
                out.insert(key.clone(), Entry { key, kind: kind.into(), name, owner: None, trait_impl: false, public: item_vis(other), pub_fields, sig, idents: ids, header: None, members });
            }
        }
    }
}

// ------------------------------------------------------------------ verus contracts in source

#[derive(Clone)]
struct VFn {
    file: String,
    owner: Option<String>,
    name: String,
    item: verus_syn::ItemFn,
}

fn vtoks<T: ToTokens>(t: &T) -> String {
    t.to_token_stream().to_string()
}

fn verus_fns_in(src: &str, file: &str) -> Result<Vec<VFn>, String> {
    // the trusted files are checked byte-for-byte, not as proof code
    if TRUSTED_FILES.iter().any(|t| file == *t || file.ends_with(&format!("/{t}"))) {
        return Ok(vec![]);
    }
    let f = syn::parse_file(src).map_err(|e| format!("{file}: parse error: {e}"))?;
    let mut out = vec![];
    fn from_verus(items: &[verus_syn::Item], file: &str, out: &mut Vec<VFn>) {
        for it in items {
            match it {
                verus_syn::Item::Fn(f) => out.push(VFn { file: file.into(), owner: None, name: f.sig.ident.to_string(), item: f.clone() }),
                verus_syn::Item::Impl(im) => {
                    let ty = vtoks(&im.self_ty).replace(' ', "");
                    let ty = ty.split('<').next().unwrap_or(&ty).to_string();
                    let ty = ty.rsplit("::").next().unwrap_or(&ty).to_string();
                    for ii in &im.items {
                        if let verus_syn::ImplItem::Fn(m) = ii {
                            let as_fn = verus_syn::ItemFn { attrs: m.attrs.clone(), vis: m.vis.clone(), sig: m.sig.clone(), block: Box::new(m.block.clone()), semi_token: m.semi_token };
                            out.push(VFn { file: file.into(), owner: Some(ty.clone()), name: m.sig.ident.to_string(), item: as_fn });
                        }
                    }
                }
                verus_syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        from_verus(inner, file, out);
                    }
                }
                _ => {}
            }
        }
    }
    fn walk(items: &[syn::Item], file: &str, out: &mut Vec<VFn>) -> Result<(), String> {
        for it in items {
            match it {
                syn::Item::Macro(m) if m.mac.path.segments.last().map(|s| s.ident == "verus").unwrap_or(false) => {
                    let inner: verus_syn::File = verus_syn::parse2(m.mac.tokens.clone()).map_err(|e| format!("{file}: inside verus! (line {}): {e}", e.span().start().line))?;
                    from_verus(&inner.items, file, out);
                }
                syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        walk(inner, file, out)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    walk(&f.items, file, &mut out)?;
    Ok(out)
}

/// Trusted files shipped by vopt: exempt from the bans, and must stay byte-identical.
pub(crate) const TRUSTED_FILES: &[&str] = &["vopt_std_specs.rs", "vopt_atomic.rs", "vopt_ieee64.rs", "vopt_ieee32.rs"];

fn uses_trace(f: &verus_syn::ItemFn) -> bool {
    let t = f.to_token_stream().to_string().replace(' ', "");
    t.contains("Tracked<&mutTrace>") || t.contains("Trace::new") || t.contains(".vopt_")
}

/// `Trace::new()` only as the first statement of a shim: `fn f(args) { let tracked mut t =
/// Trace::new(); f_vopt_traced(args, Tracked(&mut t)) }`, and `f_vopt_traced` exists. A trace
/// created anywhere else could record events that no contract pins.
fn trace_rules(vs: &[VFn], side: &str) -> Vec<String> {
    let mut problems = vec![];
    for v in vs {
        let label = label_of(v);
        let toks = v.item.to_token_stream().to_string().replace(' ', "");
        let n = toks.matches("Trace::new").count();
        if n == 0 || v.file.ends_with("vopt_atomic.rs") {
            continue;
        }
        let partner = format!("{}{}", v.name, crate::krate::TRACED_SUFFIX);
        let stmts: Vec<String> = v.item.block.stmts.iter().map(|s| s.to_token_stream().to_string().replace(' ', "")).collect();
        let shim = n == 1
            && stmts.len() == 2
            && stmts[0].starts_with("lettrackedmut")
            && stmts[0].ends_with("Trace::new();")
            && stmts[1].contains(&partner)
            && vs.iter().any(|w| w.name == partner && w.owner == v.owner);
        if !shim {
            problems.push(format!(
                "{side}: `{label}`: `Trace::new()` is only allowed in a shim (`let tracked mut t = Trace::new(); {partner}(.., Tracked(&mut t))` as the whole body, with `{partner}` next to it); a trace created elsewhere would hide atomic operations from the contracts"
            ));
        }
    }
    problems
}

/// Direct atomic operations (not through the `vopt_*` wrappers) inside `verus!` code: their
/// effects would be missing from the trace. Uses rustc's MIR, where every call is resolved to its
/// real type (so `slice::swap` is not confused with `AtomicU32::swap`).
pub fn direct_atomic_calls(dir: &Path, pkg: &str, pkg_dir: &str, timeout: Duration) -> Vec<String> {
    let pdir = dir.join(pkg_dir);
    let mentions = rs_files(&pdir).iter().any(|p| {
        !p.file_name().map(|n| n == "vopt_atomic.rs").unwrap_or(false) && std::fs::read_to_string(p).map(|s| s.contains("Atomic") || s.contains("atomic::")).unwrap_or(false)
    });
    if !mentions {
        return vec![];
    }
    let o = crate::proc::run_env(
        "cargo",
        &["rustc", "-p", pkg, "--lib", "-q", "--profile", "check", "--", "-Zunpretty=mir", "-Zmir-include-spans=yes"],
        &pdir,
        timeout,
        false,
        &[("RUSTC_BOOTSTRAP", "1")],
    );
    if o.status != Some(0) {
        return vec![format!("could not get MIR to check atomic operations:\n{}", o.stderr.chars().rev().take(3000).collect::<String>().chars().rev().collect::<String>())];
    }
    let allowed = ["new", "into_inner", "get_mut", "as_ptr", "default", "from", "from_mut"];
    // verus! line ranges per file (paths as rustc prints them: relative to the workspace root)
    let mut ranges: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();
    let mut range_of = |file: &str| -> Vec<(usize, usize)> {
        if let Some(r) = ranges.get(file) {
            return r.clone();
        }
        let cands = [dir.join(file), pdir.join(file)];
        let mut r = vec![];
        for c in &cands {
            if let Ok(src) = std::fs::read_to_string(c) {
                if let Ok(f) = syn::parse_file(&src) {
                    fn walk(items: &[syn::Item], out: &mut Vec<(usize, usize)>) {
                        for it in items {
                            match it {
                                syn::Item::Macro(m) if m.mac.path.segments.last().map(|s| s.ident == "verus").unwrap_or(false) => {
                                    let sp = syn::spanned::Spanned::span(m);
                                    out.push((sp.start().line, sp.end().line));
                                }
                                syn::Item::Mod(m) => {
                                    if let Some((_, inner)) = &m.content {
                                        walk(inner, out)
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    walk(&f.items, &mut r);
                }
                break;
            }
        }
        ranges.insert(file.to_string(), r.clone());
        r
    };
    let mut out = vec![];
    for line in o.stdout.lines() {
        let hit = mir_atomic_call(line, &allowed);
        let Some((what, file, ln)) = hit else { continue };
        if file.ends_with("vopt_atomic.rs") {
            continue;
        }
        if range_of(&file).iter().any(|(a, b)| *a <= ln && ln <= *b) {
            let msg = if what.contains("fence") {
                format!("{file}:{ln}: `{what}` inside verus! code: fences are not supported by the atomic trace yet")
            } else {
                format!("{file}:{ln}: direct atomic operation `{what}` inside verus! code; use the traced wrapper (`x.vopt_{}(.., Tracked(t))`) so the trace records it", what.rsplit("::").next().unwrap_or(""))
            };
            if !out.contains(&msg) {
                out.push(msg);
            }
        }
    }
    out
}

/// One MIR line `_3 = Atomic::<u32>::store(..) -> [..]; // scope 0 at src/lib.rs:52:5: 52:54`
/// -> (`Atomic::store`, `src/lib.rs`, 52) for atomic methods (except `allowed`) and fences.
fn mir_atomic_call(line: &str, allowed: &[&str]) -> Option<(String, String, usize)> {
    let (code, span) = line.split_once("// scope ")?;
    let span = span.split_once(" at ")?.1;
    let mut sp = span.split(':');
    let file = sp.next()?.to_string();
    let ln: usize = sp.next()?.trim().parse().ok()?;
    let rhs = code.split_once(" = ")?.1.trim_start();
    let callee = rhs.split('(').next()?;
    // drop generic arguments: `Atomic::<u32>::store` -> `Atomic::store`
    let mut plain = String::new();
    let mut depth = 0;
    for ch in callee.chars() {
        match ch {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ if depth == 0 => plain.push(ch),
            _ => {}
        }
    }
    let segs: Vec<&str> = plain.split("::").filter(|s| !s.is_empty()).collect();
    let last = *segs.last()?;
    if segs.len() >= 2 && segs[segs.len() - 2].starts_with("Atomic") {
        if allowed.contains(&last) {
            return None;
        }
        return Some((format!("{}::{last}", segs[segs.len() - 2]), file, ln));
    }
    if (last == "fence" || last == "compiler_fence") && plain.contains("sync::atomic") {
        return Some((last.to_string(), file, ln));
    }
    None
}

fn verus_macros(items: &[syn::Item], out: &mut Vec<TokenStream>) {
    for it in items {
        match it {
            syn::Item::Macro(m) if m.mac.path.segments.last().map(|s| s.ident == "verus").unwrap_or(false) => out.push(m.mac.tokens.clone()),
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    verus_macros(inner, out)
                }
            }
            _ => {}
        }
    }
}

fn rs_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = vec![];
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        let Ok(rd) = std::fs::read_dir(d) else { return };
        let mut ents: Vec<_> = rd.flatten().collect();
        ents.sort_by_key(|e| e.path());
        for e in ents {
            let p = e.path();
            let name = e.file_name().to_string_lossy().to_string();
            if p.is_dir() {
                if name != "target" && !name.starts_with('.') {
                    walk(&p, out);
                }
            } else if name.ends_with(".rs") {
                out.push(p);
            }
        }
    }
    walk(dir, &mut out);
    out
}

fn is_mode_exec(f: &verus_syn::ItemFn) -> bool {
    !matches!(f.sig.mode, verus_syn::FnMode::Spec(_) | verus_syn::FnMode::SpecChecked(_) | verus_syn::FnMode::Proof(_) | verus_syn::FnMode::ProofAxiom(_))
}

fn is_mode_spec(f: &verus_syn::ItemFn) -> bool {
    matches!(f.sig.mode, verus_syn::FnMode::Spec(_) | verus_syn::FnMode::SpecChecked(_))
}

/// Test code: `#[test]` fns and `#[cfg(test)]` items (anywhere), as (file, tokens) strings.
fn test_items(src: &str) -> Vec<String> {
    let Ok(f) = syn::parse_file(src) else { return vec!["<unparsable>".into()] };
    fn is_test(attrs: &[syn::Attribute]) -> bool {
        attrs.iter().any(|a| {
            let p = a.path().to_token_stream().to_string();
            p == "test" || (p == "cfg" && a.to_token_stream().to_string().contains("test"))
        })
    }
    fn walk(items: &[syn::Item], out: &mut Vec<String>) {
        for it in items {
            let attrs: &[syn::Attribute] = match it {
                syn::Item::Fn(f) => &f.attrs,
                syn::Item::Mod(m) => &m.attrs,
                syn::Item::Impl(i) => &i.attrs,
                syn::Item::Struct(s) => &s.attrs,
                syn::Item::Const(c) => &c.attrs,
                syn::Item::Static(s) => &s.attrs,
                syn::Item::Use(u) => &u.attrs,
                _ => &[],
            };
            if is_test(attrs) {
                out.push(it.to_token_stream().to_string());
            } else if let syn::Item::Mod(m) = it {
                if let Some((_, inner)) = &m.content {
                    walk(inner, out);
                }
            }
        }
    }
    let mut out = vec![];
    walk(&f.items, &mut out);
    out
}


// ------------------------------------------------------------------ lossy views

/// `final(self)@ == ...` pins only what the view keeps. For a crate type whose `View` is not the
/// identity (`*self`), a candidate could change the fields the view drops, and unchanged code
/// reading them would behave differently. So `@` pins on such types are rejected, unless the
/// type's layout changed (a data refinement: then every method and field user of the type is
/// in the checked set anyway).
pub(crate) fn lossy_view_problems(views: &BTreeMap<String, bool>, f: &verus_syn::ItemFn, owner: &Option<String>, label: &str, refined: &BTreeSet<String>) -> Vec<String> {
    use verus_syn::{FnArgKind, ReturnType, Type};
    let ty_name = |t: &Type| -> String {
        let t = match t {
            Type::Reference(r) => &*r.elem,
            other => other,
        };
        let s = vtoks(t).replace(' ', "");
        let s = s.split('<').next().unwrap_or(&s).to_string();
        let s = s.rsplit("::").next().unwrap_or(&s).to_string();
        if s == "Self" {
            owner.clone().unwrap_or(s)
        } else {
            s
        }
    };
    let mut types: BTreeMap<String, String> = BTreeMap::new(); // output -> type
    if let ReturnType::Type(_, _, Some(p), ty) = &f.sig.output {
        types.insert(vtoks(&p.1), ty_name(ty));
    }
    for a in &f.sig.inputs {
        match &a.kind {
            FnArgKind::Receiver(_) => {
                if let Some(o) = owner {
                    types.insert("self".into(), o.clone());
                }
            }
            FnArgKind::Typed(pt) => {
                types.insert(vtoks(&pt.pat).replace("mut ", ""), ty_name(&pt.ty));
            }
        }
    }
    let spec = crate::verus::entry_spec(f);
    let mut out = vec![];
    for c in &spec.ensures {
        let lhs = c.split("==").next().unwrap_or("").replace(' ', "");
        if !lhs.contains('@') {
            continue;
        }
        let o = lhs.trim_start_matches("final(").trim_start_matches("(*").trim_start_matches('*').split(|ch| ch == ')' || ch == '@').next().unwrap_or("").to_string();
        let Some(t) = types.get(&o) else { continue };
        if views.get(t) == Some(&false) && !refined.contains(t) {
            out.push(format!(
                "`{label}`: `{c}` pins `{o}` only through `{t}`'s view, which is not the identity; a candidate could change the fields it drops. Pin the value itself (`final({o}) == ...` / `{o} == ...`) or make `{t}`'s view `*self`."
            ));
        }
    }
    out
}

/// Field names of every struct in the package (inside or outside `verus!`).
fn struct_fields(pdir: &Path) -> BTreeMap<String, Vec<String>> {
    let mut out = BTreeMap::new();
    fn plain(items: &[syn::Item], out: &mut BTreeMap<String, Vec<String>>) {
        for it in items {
            match it {
                syn::Item::Struct(s) => {
                    let f: Vec<String> = s.fields.iter().enumerate().map(|(i, f)| f.ident.as_ref().map(|x| x.to_string()).unwrap_or_else(|| i.to_string())).collect();
                    out.insert(s.ident.to_string(), f);
                }
                syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        plain(inner, out)
                    }
                }
                syn::Item::Macro(m) if m.mac.path.segments.last().map(|s| s.ident == "verus").unwrap_or(false) => {
                    if let Ok(vf) = verus_syn::parse2::<verus_syn::File>(m.mac.tokens.clone()) {
                        fn vwalk(items: &[verus_syn::Item], out: &mut BTreeMap<String, Vec<String>>) {
                            for it in items {
                                match it {
                                    verus_syn::Item::Struct(s) => {
                                        let f: Vec<String> = s.fields.iter().enumerate().map(|(i, f)| f.ident.as_ref().map(|x| x.to_string()).unwrap_or_else(|| i.to_string())).collect();
                                        out.insert(s.ident.to_string(), f);
                                    }
                                    verus_syn::Item::Mod(m) => {
                                        if let Some((_, inner)) = &m.content {
                                            vwalk(inner, out)
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        vwalk(&vf.items, out);
                    }
                }
                _ => {}
            }
        }
    }
    for p in rs_files(pdir) {
        if let Ok(src) = std::fs::read_to_string(&p) {
            if let Ok(f) = syn::parse_file(&src) {
                plain(&f.items, &mut out);
            }
        }
    }
    out
}

/// For every crate type with a `View` impl inside `verus!`: is the view lossless? Accepted:
/// `*self`, or a tuple of exactly the type's fields (`(self.a, self.b)`), each once.
fn views_of_with(vs: &[VFn], fields: &BTreeMap<String, Vec<String>>) -> BTreeMap<String, bool> {
    vs.iter()
        .filter(|v| v.name == "view" && is_mode_spec(&v.item) && v.owner.is_some())
        .map(|v| {
            let owner = v.owner.clone().unwrap();
            let body = vtoks(&v.item.block).replace(' ', "");
            let mut ok = body == "{*self}" || body == "{self.clone()}";
            if !ok {
                if let Some(inner) = body.strip_prefix("{(").and_then(|b| b.strip_suffix(")}")) {
                    let mut got: Vec<String> = inner.split(',').filter(|x| !x.is_empty()).map(|x| x.to_string()).collect();
                    let mut want: Vec<String> = fields.get(&owner).cloned().unwrap_or_default().into_iter().map(|f| format!("self.{f}")).collect();
                    got.sort();
                    want.sort();
                    ok = !want.is_empty() && got == want;
                }
            }
            (owner, ok)
        })
        .collect()
}


/// Lossy-view problems for one target fn, scanning the package's sources for View impls
/// (single-function mode).
pub fn view_problems_for(pkg_dir: &Path, f: &verus_syn::ItemFn, owner: &Option<String>, label: &str) -> Vec<String> {
    let mut vs = vec![];
    for p in rs_files(pkg_dir) {
        if let Ok(src) = std::fs::read_to_string(&p) {
            if let Ok(v) = verus_fns_in(&src, &p.to_string_lossy()) {
                vs.extend(v);
            }
        }
    }
    lossy_view_problems(&views_of_with(&vs, &struct_fields(pkg_dir)), f, owner, label, &BTreeSet::new())
}


// ------------------------------------------------------------------ black boxes and bans

/// A crate fn Verus cannot handle may be marked `#[verifier::external_body]` in the original,
/// with no requires/ensures: Verus then knows nothing about its result (so no output that depends
/// on it can be proved), but code around it can be. (name, owner, file, tokens, line range)
fn black_boxes(vs: &[VFn]) -> Vec<(VFn, String, (usize, usize))> {
    vs.iter()
        .filter(|v| v.item.attrs.iter().any(|a| vtoks(a).replace(' ', "").contains("external_body")))
        .map(|v| {
            let sp = verus_syn::spanned::Spanned::span(&v.item);
            (v.clone(), vtoks(&v.item), (sp.start().line, sp.end().line))
        })
        .collect()
}

/// `vopt_deref_f64(e) op y` erases to `e op y`, which is the same operation only if `e: &f64`
/// (std's forward_ref impl). The wrapper takes `&f64`, but deref coercion would also accept a
/// reference to a crate type with `Deref<Target = f64>`, whose own `&T op y` impl could differ.
/// So the wrapper is refused in a crate that defines such a type.
fn deref_guard(pdir: &Path) -> Vec<String> {
    let mut uses = vec![];
    let mut targets = vec![];
    for p in rs_files(pdir) {
        if p.file_name().map(|n| TRUSTED_FILES.contains(&n.to_string_lossy().as_ref())).unwrap_or(false) {
            continue;
        }
        let Ok(src) = std::fs::read_to_string(&p) else { continue };
        let rel = p.strip_prefix(pdir).unwrap_or(&p).to_string_lossy().to_string();
        if src.contains("vopt_deref_f64") || src.contains("vopt_deref_f32") {
            uses.push(rel.clone());
        }
        let flat: String = src.split_whitespace().collect();
        if flat.contains("typeTarget=f64") || flat.contains("typeTarget=f32") || flat.contains("Deref<Target=f64>") || flat.contains("Deref<Target=f32>") {
            targets.push(rel);
        }
    }
    if uses.is_empty() || targets.is_empty() {
        return vec![];
    }
    vec![format!(
        "`vopt_deref_f64/f32` (in {}) cannot be used in this crate: {} defines a type that derefs to a float, so the wrapper could stand for that type's own operator impl",
        uses.join(", "),
        targets.join(", ")
    )]
}

fn label_of(v: &VFn) -> String {
    match &v.owner {
        Some(o) => format!("{o}::{}", v.name),
        None => v.name.clone(),
    }
}

/// Banned constructs in the package's verus! blocks, except the `external_body` attribute of an
/// allowed black box (no requires/ensures; `allowed` = labels the original declared).
fn bans(pdir: &Path, vs: &[VFn], allowed: Option<&BTreeMap<String, String>>) -> (Vec<String>, Vec<String>) {
    let mut problems = vec![];
    let mut boxes = vec![];
    let bb = black_boxes(vs);
    // deterministic black boxes: `vopt_box_*` declarations and their purity (see purebox.rs)
    let decls: BTreeMap<String, verus_syn::ItemFn> =
        vs.iter().filter(|v| v.name.starts_with(crate::purebox::PREFIX)).map(|v| (v.name.clone(), v.item.clone())).collect();
    problems.extend(crate::purebox::decl_problems(&decls));
    let decl_lines: Vec<(String, usize, usize)> = vs
        .iter()
        .filter(|v| decls.contains_key(&v.name))
        .map(|v| {
            let sp = verus_syn::spanned::Spanned::span(&v.item);
            (v.file.clone(), sp.start().line, sp.end().line)
        })
        .collect();
    problems.extend(deref_guard(pdir));
    let mut index: Option<crate::purebox::CrateIndex> = None;
    for (v, toks, _) in &bb {
        let l = label_of(v);
        let sp = crate::verus::entry_spec(&v.item);
        if !sp.requires.is_empty() || !sp.ensures.is_empty() {
            let sh = crate::purebox::shape_problems(&v.item, &v.owner, &l, &decls);
            if sh.is_empty() {
                let ix = index.get_or_insert_with(|| crate::purebox::CrateIndex::build(pdir, &rs_files(pdir)));
                let floats = crate::purebox::box_signature(&v.item).map(|(ps, _, _)| ps.iter().any(|p| matches!(p.1.replace(' ', "").as_str(), "f64" | "f32"))).unwrap_or(true);
                problems.extend(ix.purity_problems(&l, &v.item.block.to_token_stream(), floats));
            } else {
                problems.extend(sh);
            }
        }
        if let Some(a) = allowed {
            match a.get(&l) {
                Some(t) if t == toks => {}
                Some(_) => problems.push(format!("`{l}`: a black box (external_body) must stay exactly as in the original (its code is not verified)")),
                None => problems.push(format!("`{l}`: new external_body black box; only the original may declare them (in the lift)")),
            }
        }
        boxes.push(l);
    }
    for p in rs_files(pdir) {
        let rel = p.strip_prefix(pdir).unwrap_or(&p).to_string_lossy().to_string();
        // the reviewed std specs (trusted, checked byte-for-byte by the orchestrator)
        if p.file_name().map(|n| TRUSTED_FILES.contains(&n.to_string_lossy().as_ref())).unwrap_or(false) {
            continue;
        }
        let Ok(src) = std::fs::read_to_string(&p) else { continue };
        let Ok(f) = syn::parse_file(&src) else { continue };
        let ranges: Vec<(usize, usize)> = bb.iter().filter(|(v, _, _)| v.file == rel).map(|(_, _, r)| *r).collect();
        let mut ms = vec![];
        verus_macros(&f.items, &mut ms);
        for ts in ms {
            for v in crate::verus::banned_violations(ts, true) {
                let j = serde_json::to_value(&v).unwrap_or_default();
                let line = j["line"].as_u64().unwrap_or(0) as usize;
                let msg = j["msg"].as_str().unwrap_or("").to_string();
                if msg.contains("external") && ranges.iter().any(|(a, b)| *a <= line && line <= *b) {
                    continue;
                }
                if msg.contains("`uninterp`") && decl_lines.iter().any(|(f, a, b)| *f == rel && *a <= line && line <= *b) {
                    continue;
                }
                problems.push(format!("{rel} line {line}: {msg}"));
            }
        }
    }
    (problems, boxes)
}

/// Lift phase: the original copy, with specs. No banned constructs (black boxes allowed); the
/// entry fn has a contract pinning every output (no requires unless allowed).
pub fn lift(lifted: &Path, pkg: Option<&str>, pkg_dir: &str, entries: &[String], allow_requires: bool) -> Value {
    let pdir = lifted.join(pkg_dir);
    let mut vs = vec![];
    let mut problems = vec![];
    for p in rs_files(&pdir) {
        let rel = p.strip_prefix(&pdir).unwrap_or(&p).to_string_lossy().to_string();
        if let Ok(src) = std::fs::read_to_string(&p) {
            match verus_fns_in(&src, &rel) {
                Ok(v) => vs.extend(v),
                Err(e) => problems.push(e),
            }
        }
    }
    let (bp, boxes) = bans(&pdir, &vs, None);
    problems.extend(bp);
    problems.extend(trace_rules(&vs, "original"));
    if !boxes.is_empty() && vs.iter().any(|v| uses_trace(&v.item)) {
        problems.push("black boxes (external_body) cannot be combined with atomic traces: a black box could perform atomic operations the trace does not record".into());
    }
    if let Some(pkg) = pkg {
        problems.extend(direct_atomic_calls(lifted, pkg, pkg_dir, Duration::from_secs(900)));
    }
    let views = views_of_with(&vs, &struct_fields(&pdir));
    let mut conditional = false;
    let mut float_bounds: Vec<Value> = vec![];
    let mut contracts = vec![];
    for e in entries {
        let (owner, name) = match e.rsplit_once("::") {
            Some((o, n)) => (Some(o.rsplit("::").next().unwrap_or(o).to_string()), n.to_string()),
            None => (None, e.clone()),
        };
        let hits: Vec<&VFn> = vs.iter().filter(|v| v.name == name && v.owner == owner && is_mode_exec(&v.item)).collect();
        let Some(v) = hits.first() else {
            problems.push(format!("`{e}` is not inside a `verus!` block"));
            continue;
        };
        let sp = crate::verus::entry_spec(&v.item);
        if !sp.requires.is_empty() {
            conditional = true;
            if !allow_requires {
                problems.push(format!("`{e}` must not have `requires`: its callers are outside Verus, so a precondition would be an unchecked assumption"));
            }
        }
        match crate::verus::outputs(&v.item) {
            Err(m) => problems.push(format!("`{e}`: {m}")),
            Ok(outs) => {
                if outs.is_empty() {
                    problems.push(format!("`{e}` has no outputs to pin"));
                }
                for o in &outs {
                    if !sp.ensures.iter().any(|c| crate::verus::pins(c, o, &outs)) {
                        problems.push(format!("`{e}`: no ensures clause pins output `{o}` (need `{o} == <expression of the inputs>`, with `old(..)` for initial values of `&mut` parameters; for floats `same({o}, <expression>)`)"));
                    }
                    let exact = sp.ensures.iter().any(|c| {
                        let on = crate::verus::FLOAT_TOLERANCE.swap(false, std::sync::atomic::Ordering::Relaxed);
                        let p = crate::verus::pins(c, o, &outs);
                        crate::verus::FLOAT_TOLERANCE.store(on, std::sync::atomic::Ordering::Relaxed);
                        p
                    });
                    if !exact {
                        for c in sp.ensures.iter().filter(|c| crate::verus::float_bound(c, o, &outs) || crate::verus::witness_bound(c, o, &outs)) {
                            float_bounds.push(json!({ "fn": e, "output": o, "bound": c }));
                        }
                    }
                }
            }
        }
        problems.extend(lossy_view_problems(&views, &v.item, &owner, e, &BTreeSet::new()));
        contracts.push(json!({ "fn": e, "spec": sp }));
    }
    json!({ "ok": problems.is_empty(), "problems": problems, "contracts": contracts, "blackBoxes": boxes, "conditional": conditional, "floatBounds": float_bounds })
}

// ------------------------------------------------------------------ check

pub fn check(lifted: &Path, cand: &Path, pkg: &str, pkg_dir: &str, allow_requires: bool, timeout: Duration) -> Value {
    let mut problems: Vec<String> = vec![];
    let (lf, kf) = match (expand(lifted, pkg, timeout), expand(cand, pkg, timeout)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) => return json!({ "ok": false, "compile": true, "problems": [format!("original (lifted) copy does not build: {e}")] }),
        (_, Err(e)) => return json!({ "ok": false, "compile": true, "problems": [format!("candidate does not build:\n{e}")] }),
    };
    let base = items_map(&lf);
    let now = items_map(&kf);
    let mut eb = BTreeMap::new();
    entries(&lf.items, "", &mut eb);
    let mut en = BTreeMap::new();
    entries(&kf.items, "", &mut en);

    let changed: BTreeSet<String> = base.iter().filter(|(k, v)| now.get(*k).map(|n| n != *v).unwrap_or(false)).map(|(k, _)| k.clone()).collect();
    let added: BTreeSet<String> = now.keys().filter(|k| !base.contains_key(*k)).cloned().collect();
    let removed: BTreeSet<String> = base.keys().filter(|k| !now.contains_key(*k)).cloned().collect();
    let meta = |k: &str| en.get(k).or_else(|| eb.get(k)).cloned();

    // non-fn items that changed: their names make every fn that mentions them "affected"
    let mut touched_names: BTreeMap<String, String> = BTreeMap::new();
    let mut touched_headers: BTreeSet<String> = BTreeSet::new();
    let mut refined_types: BTreeSet<String> = BTreeSet::new();
    let mut touched_types: BTreeSet<String> = BTreeSet::new();
    for k in changed.iter().chain(&added).chain(&removed) {
        let Some(e) = meta(k) else { continue };
        if e.kind == "fn" {
            continue;
        }
        if e.kind == "impl" {
            touched_headers.insert(k.clone());
            continue;
        }
        touched_names.insert(e.name.clone(), k.clone());
        if matches!(e.kind.as_str(), "struct" | "enum" | "union") {
            // a field's meaning may change without its name: every method of the type and every
            // fn naming one of its fields (tuple fields `.0` included via the type's methods) is affected
            touched_types.insert(e.name.clone());
            for m in eb.get(k).map(|w| w.members.clone()).unwrap_or_default().into_iter().chain(en.get(k).map(|w| w.members.clone()).unwrap_or_default()) {
                touched_names.entry(m).or_insert_with(|| k.clone());
            }
        }
        let was = eb.get(k);
        match e.kind.as_str() {
            "struct" | "enum" | "union" | "type" | "trait" => {
                let public_layout = was.map(|w| w.public && (w.kind != "struct" || w.pub_fields)).unwrap_or(false);
                if public_layout {
                    problems.push(format!("`{k}`: a public type changed. Only private types (or pub structs with private fields) may change: anything else changes the crate's API."));
                } else if was.is_some() {
                    refined_types.insert(e.name.clone());
                }
            }
            "const" | "static" => {
                if was.map(|w| w.public).unwrap_or(false) && changed.contains(k) {
                    problems.push(format!("`{k}`: a public const/static changed (part of the crate's API)"));
                }
            }
            _ => {}
        }
    }

    // changed set of fns
    let mut cset: BTreeMap<String, String> = BTreeMap::new(); // key -> why
    for k in &changed {
        if meta(k).map(|e| e.kind == "fn").unwrap_or(false) {
            cset.insert(k.clone(), "code changed".into());
        }
    }
    for k in &added {
        if meta(k).map(|e| e.kind == "fn").unwrap_or(false) {
            cset.insert(k.clone(), "added".into());
        }
    }
    for k in &removed {
        if meta(k).map(|e| e.kind == "fn").unwrap_or(false) {
            cset.insert(k.clone(), "removed".into());
        }
    }
    for (k, e) in &en {
        if e.kind != "fn" || cset.contains_key(k) {
            continue;
        }
        if let Some(h) = &e.header {
            if touched_headers.contains(h) {
                cset.insert(k.clone(), "its impl block's header changed".into());
                continue;
            }
        }
        if let Some(o) = e.owner.as_ref().filter(|o| touched_types.contains(*o)) {
            cset.insert(k.clone(), format!("method of `{o}`, whose layout changed"));
            continue;
        }
        if let Some((n, item)) = touched_names.iter().find(|(n, _)| e.idents.contains(*n)) {
            cset.insert(k.clone(), format!("uses `{n}`, which changed ({item})"));
        }
    }

    // exposure
    let names_c: BTreeSet<String> = cset.keys().filter_map(|k| meta(k)).map(|e| e.name).collect();
    let mut exposed: Vec<Value> = vec![];
    let mut exposed_fns: Vec<Entry> = vec![];
    for (k, why) in &cset {
        let was = eb.get(k);
        let is = en.get(k);
        match (was, is) {
            (Some(w), None) => {
                if w.public {
                    problems.push(format!("`{k}`: a public fn was removed (changes the crate's API)"));
                }
            }
            (None, Some(n)) => {
                if n.public && !n.trait_impl {
                    problems.push(format!("`{k}`: new public fn (changes the crate's API; make it private)"));
                }
            }
            (Some(w), Some(n)) => {
                let mut reasons: Vec<String> = vec![];
                if w.public {
                    reasons.push("public".into());
                }
                if w.trait_impl {
                    reasons.push("trait method (callable through the trait)".into());
                }
                let callers: Vec<String> = en
                    .values()
                    .filter(|g| !cset.contains_key(&g.key) && matches!(g.kind.as_str(), "fn" | "const" | "static") && g.key != *k && g.idents.contains(&n.name))
                    .map(|g| g.key.clone())
                    .take(5)
                    .collect();
                if !callers.is_empty() {
                    reasons.push(format!("used by unchanged code: {}", callers.join(", ")));
                }
                if !reasons.is_empty() {
                    if w.sig != n.sig {
                        problems.push(format!("`{k}` is observable from unchanged code ({}), so its signature must not change:\n  before: {}\n  after:  {}", reasons.join("; "), w.sig, n.sig));
                    }
                    exposed.push(json!({ "key": k, "name": n.name, "owner": n.owner, "why": why, "reasons": reasons }));
                    exposed_fns.push(n.clone());
                }
            }
            _ => {}
        }
    }
    let _ = names_c;

    // contracts: proved on the original (L), carried unchanged into K
    let pdir_l = lifted.join(pkg_dir);
    let pdir_k = cand.join(pkg_dir);
    let mut vl: Vec<VFn> = vec![];
    let mut vk: Vec<VFn> = vec![];
    let mut tests_l: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut tests_k: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (dir, vs, ts, side) in [(&pdir_l, &mut vl, &mut tests_l, "original"), (&pdir_k, &mut vk, &mut tests_k, "candidate")] {
        for p in rs_files(dir) {
            let rel = p.strip_prefix(dir).unwrap_or(&p).to_string_lossy().to_string();
            let Ok(src) = std::fs::read_to_string(&p) else { continue };
            let in_test_dir = rel.starts_with("tests/") || rel.starts_with("benches/") || rel.starts_with("examples/");
            if in_test_dir {
                ts.insert(rel.clone(), vec![src.clone()]);
                continue;
            }
            ts.insert(rel.clone(), test_items(&src));
            match verus_fns_in(&src, &rel) {
                Ok(v) => vs.extend(v),
                Err(e) => problems.push(format!("{side}: {e}")),
            }
        }
    }
    for p in rs_files(&pdir_l).into_iter().filter(|p| p.file_name().map(|n| TRUSTED_FILES.contains(&n.to_string_lossy().as_ref())).unwrap_or(false)) {
        let rel = p.strip_prefix(&pdir_l).unwrap_or(&p).to_path_buf();
        if std::fs::read(&p).ok() != std::fs::read(pdir_k.join(&rel)).ok() {
            problems.push(format!("{}: the reviewed trusted files (std specs, atomic wrappers) must not change", rel.display()));
        }
    }
    problems.extend(direct_atomic_calls(cand, pkg, pkg_dir, timeout));
    let allowed_boxes: BTreeMap<String, String> = black_boxes(&vl).into_iter().map(|(v, t, _)| (label_of(&v), t)).collect();
    let (bp, boxes) = bans(&pdir_k, &vk, Some(&allowed_boxes));
    problems.extend(bp);
    // a black box's code is not verified: it must be unchanged
    for (v, _, _) in black_boxes(&vl) {
        if cset.iter().any(|(k, _)| meta(k).map(|e| e.name == v.name && e.owner == v.owner).unwrap_or(false)) {
            problems.push(format!("`{}`: black boxes (external_body) are not verified, so their code must not change", label_of(&v)));
        }
    }
    // tests and benches are read-only
    for (f, items) in &tests_l {
        match tests_k.get(f) {
            Some(k) if k == items => {}
            _ => problems.push(format!("{f}: test/bench code changed or was removed (tests and benchmarks are read-only)")),
        }
    }
    for (f, items) in &tests_k {
        if !tests_l.contains_key(f) && !items.is_empty() {
            problems.push(format!("{f}: new test/bench code (tests and benchmarks are read-only)"));
        }
    }

    // atomic-trace model: traces are created only in shims; the traced partner of every
    // changed shim needs a frozen contract pinning its trace (like an exposed fn)
    problems.extend(trace_rules(&vl, "original"));
    problems.extend(trace_rules(&vk, "candidate"));
    if !allowed_boxes.is_empty() && vk.iter().any(|v| uses_trace(&v.item)) {
        problems.push("black boxes (external_body) cannot be combined with atomic traces: a black box could perform atomic operations the trace does not record".into());
    }
    for (k, _) in &cset {
        let Some(n) = en.get(k) else { continue };
        let partner = format!("{}{}", n.name, crate::krate::TRACED_SUFFIX);
        if vk.iter().any(|v| v.name == partner && v.owner == n.owner) && !exposed_fns.iter().any(|e| e.name == partner && e.owner == n.owner) {
            let mut pe = n.clone();
            pe.name = partner.clone();
            exposed.push(json!({ "key": format!("{k} (traced)"), "name": partner, "owner": n.owner, "why": "traced body of a changed shim", "reasons": ["its atomic trace is observable by other threads"] }));
            exposed_fns.push(pe);
        }
    }

    let find = |vs: &[VFn], owner: &Option<String>, name: &str, exec: bool| -> Vec<VFn> {
        vs.iter().filter(|v| v.name == name && &v.owner == owner && (is_mode_exec(&v.item) == exec)).cloned().collect()
    };
    let views_l = views_of_with(&vl, &struct_fields(&pdir_l));
    let mut spec_roots: BTreeSet<String> = BTreeSet::new();
    let mut contracts: Vec<Value> = vec![];
    let mut conditional = false;
    let mut float_bounds: Vec<Value> = vec![];
    for e in &exposed_fns {
        let l = find(&vl, &e.owner, &e.name, true);
        let label = match &e.owner {
            Some(o) => format!("{o}::{}", e.name),
            None => e.name.clone(),
        };
        if l.is_empty() {
            problems.push(format!(
                "`{label}` is observable from unchanged code but has no contract proved on the original. In the ORIGINAL copy, put it inside `verus!` with an ensures that pins every output (and run the lift check), or change your edit so `{label}` keeps its exact old code."
            ));
            continue;
        }
        if l.len() > 1 {
            problems.push(format!("`{label}`: several fns with this name in verus! blocks of the original; rename-free disambiguation is not supported"));
            continue;
        }
        let lf = &l[0];
        let ls = crate::verus::entry_spec(&lf.item);
        if !ls.requires.is_empty() {
            conditional = true;
            if !allow_requires {
                problems.push(format!("`{label}`: has `requires`, but its callers are outside Verus, so that would be an unchecked assumption (rerun with --allow-requires to accept a conditional proof)"));
            }
        }
        match crate::verus::outputs(&lf.item) {
            Err(e) => problems.push(format!("`{label}` (original): {e}")),
            Ok(outs) => {
                for o in &outs {
                    if !ls.ensures.iter().any(|c| crate::verus::pins(c, o, &outs)) {
                        problems.push(format!("`{label}` (original): no ensures clause pins output `{o}` (need `{o} == <expression of the inputs>`; for floats `same({o}, <expression>)`)"));
                    }
                    let exact = ls.ensures.iter().any(|c| {
                        let on = crate::verus::FLOAT_TOLERANCE.swap(false, std::sync::atomic::Ordering::Relaxed);
                        let p = crate::verus::pins(c, o, &outs);
                        crate::verus::FLOAT_TOLERANCE.store(on, std::sync::atomic::Ordering::Relaxed);
                        p
                    });
                    if !exact {
                        for c in ls.ensures.iter().filter(|c| crate::verus::float_bound(c, o, &outs) || crate::verus::witness_bound(c, o, &outs)) {
                            float_bounds.push(json!({ "fn": label, "output": o, "bound": c }));
                        }
                    }
                }
            }
        }
        problems.extend(lossy_view_problems(&views_l, &lf.item, &e.owner, &label, &refined_types));
        let k = find(&vk, &e.owner, &e.name, true);
        match k.as_slice() {
            [kf] => {
                let ks = crate::verus::entry_spec(&kf.item);
                if ks.sig != ls.sig || ks.requires != ls.requires || ks.ensures != ls.ensures {
                    problems.push(format!(
                        "`{label}`: its contract must stay exactly as proved on the original:\n  original: {} requires {:?} ensures {:?}\n  now:      {} requires {:?} ensures {:?}",
                        ls.sig, ls.requires, ls.ensures, ks.sig, ks.requires, ks.ensures
                    ));
                }
                for a in &kf.item.attrs {
                    let p = a.to_token_stream().to_string();
                    if p.contains("external") || p.contains("assume") {
                        problems.push(format!("`{label}`: attribute `{p}` is not allowed"));
                    }
                }
            }
            [] => problems.push(format!("`{label}`: must stay inside `verus!` with its contract in the candidate")),
            _ => problems.push(format!("`{label}`: several candidates with this name")),
        }
        for c in ls.requires.iter().chain(&ls.ensures) {
            if let Ok(ts) = c.parse::<TokenStream>() {
                let mut ids = BTreeSet::new();
                idents_of(ts, &mut ids);
                spec_roots.extend(ids);
            }
        }
        contracts.push(json!({ "fn": label, "file": lf.file, "spec": ls }));
    }
    // spec fns the contracts depend on, transitively, must be unchanged
    let spec_l: BTreeMap<String, Vec<&VFn>> = vl.iter().filter(|v| is_mode_spec(&v.item)).fold(BTreeMap::new(), |mut m, v| {
        m.entry(v.name.clone()).or_insert_with(Vec::new).push(v);
        m
    });
    let spec_k: BTreeMap<String, Vec<&VFn>> = vk.iter().filter(|v| is_mode_spec(&v.item)).fold(BTreeMap::new(), |mut m, v| {
        m.entry(v.name.clone()).or_insert_with(Vec::new).push(v);
        m
    });
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut todo: Vec<String> = spec_roots.into_iter().collect();
    let mut frozen_specs: Vec<String> = vec![];
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let Some(ls) = spec_l.get(&n) else { continue };
        let text = |v: &[&VFn]| -> Vec<String> {
            let mut t: Vec<String> = v.iter().filter(|x| !x.owner.as_ref().map(|o| refined_types.contains(o)).unwrap_or(false) || x.name != "view").map(|x| vtoks(&x.item)).collect();
            t.sort();
            t
        };
        let lt = text(ls);
        let kt = spec_k.get(&n).map(|v| text(v)).unwrap_or_default();
        if lt != kt {
            problems.push(format!("spec fn `{n}` is used by a frozen contract and must not change"));
        }
        frozen_specs.push(n.clone());
        for v in ls {
            let mut ids = BTreeSet::new();
            idents_of(v.item.to_token_stream(), &mut ids);
            todo.extend(ids);
        }
    }
    // `@` views of types that did not change are frozen too
    for v in vl.iter().filter(|v| v.name == "view" && is_mode_spec(&v.item)) {
        let owner = v.owner.clone().unwrap_or_default();
        if refined_types.contains(&owner) {
            continue;
        }
        let same = vk.iter().any(|x| x.name == "view" && x.owner == v.owner && vtoks(&x.item) == vtoks(&v.item));
        if !same {
            problems.push(format!("the view (`@`) of `{owner}` changed, but `{owner}` itself did not: views are frozen unless the type's layout changed"));
        }
    }

    json!({
        "ok": problems.is_empty(),
        "problems": problems,
        "changed": cset.iter().map(|(k, w)| json!({"key": k, "why": w})).collect::<Vec<_>>(),
        "changedItems": changed.iter().chain(&added).chain(&removed).filter(|k| meta(k).map(|e| e.kind != "fn").unwrap_or(true)).cloned().collect::<Vec<_>>(),
        "exposed": exposed,
        "contracts": contracts,
        "frozenSpecs": frozen_specs,
        "refinedTypes": refined_types,
        "floatBounds": float_bounds,
        "conditional": conditional,
        "blackBoxes": boxes,
        "unchanged": cset.is_empty() && touched_names.is_empty() && touched_headers.is_empty(),
    })
}

// ------------------------------------------------------------------ splice into pristine

/// Module path ("" for the crate root, "a::b::" otherwise) of every file in the package's
/// module tree, following `mod x;` declarations from the library root.
fn module_files(root_file: &Path) -> Vec<(PathBuf, String)> {
    let mut out = vec![];
    fn visit(file: &Path, path: &str, is_mod_root: bool, out: &mut Vec<(PathBuf, String)>) {
        out.push((file.to_path_buf(), path.to_string()));
        let Ok(src) = std::fs::read_to_string(file) else { return };
        let Ok(f) = syn::parse_file(&src) else { return };
        let dir = if is_mod_root {
            file.parent().map(|p| p.to_path_buf()).unwrap_or_default()
        } else {
            file.with_extension("")
        };
        fn walk(items: &[syn::Item], dir: &Path, path: &str, out: &mut Vec<(PathBuf, String)>) {
            for it in items {
                if let syn::Item::Mod(m) = it {
                    let name = m.ident.to_string();
                    let sub = format!("{path}{name}::");
                    match &m.content {
                        Some((_, inner)) => walk(inner, &dir.join(&name), &sub, out),
                        None => {
                            let explicit = m.attrs.iter().find(|a| a.path().is_ident("path")).and_then(|a| match &a.meta {
                                syn::Meta::NameValue(nv) => match &nv.value {
                                    syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) => Some(s.value()),
                                    _ => None,
                                },
                                _ => None,
                            });
                            let (file, root) = if let Some(p) = explicit {
                                (dir.join(p), false)
                            } else if dir.join(format!("{name}.rs")).exists() {
                                (dir.join(format!("{name}.rs")), false)
                            } else {
                                (dir.join(&name).join("mod.rs"), true)
                            };
                            if file.exists() {
                                visit(&file, &sub, root, out);
                            }
                        }
                    }
                }
            }
        }
        walk(&f.items, &dir, path, out);
    }
    visit(root_file, "", true, &mut out);
    out
}

/// An erased item of K, printed as plain Rust. Impl items are printed with the impl's
/// indentation stripped.
/// Erased proof blocks leave `{}` statements behind; drop them from printed code.
struct DropEmpty;
impl syn::visit_mut::VisitMut for DropEmpty {
    fn visit_block_mut(&mut self, b: &mut syn::Block) {
        b.stmts.retain(|s| !matches!(s, syn::Stmt::Expr(syn::Expr::Block(eb), _) if eb.block.stmts.is_empty() && eb.label.is_none() && eb.attrs.is_empty()));
        syn::visit_mut::visit_block_mut(self, b);
    }
    fn visit_expr_mut(&mut self, e: &mut syn::Expr) {
        syn::visit_mut::visit_expr_mut(self, e);
        if let Some(m) = unexpand_vec(e) {
            *e = m;
        }
        crate::krate::strip_float_deref(e);
    }
}

/// Path of a call's callee as `a::b::c` (leading `::` dropped), if it is a plain path.
fn call_path(e: &syn::Expr) -> Option<(String, &syn::punctuated::Punctuated<syn::Expr, syn::token::Comma>)> {
    let syn::Expr::Call(c) = e else { return None };
    let syn::Expr::Path(p) = &*c.func else { return None };
    let segs = p.path.segments.iter().map(|s| s.ident.to_string()).collect::<Vec<_>>().join("::");
    Some((segs, &c.args))
}

/// The code is printed from the macro-expanded crate, so `vec!` shows up as its expansion,
/// which does not compile in a normal crate (`::alloc` needs `extern crate alloc`). Print the
/// macro again: `from_elem(x, n)` -> `vec![x; n]`, `<[_]>::into_vec(box_new([a, b]))` ->
/// `vec![a, b]`, `::alloc::vec::Vec::new()` -> `Vec::new()`.
fn unexpand_vec(e: &syn::Expr) -> Option<syn::Expr> {
    let (path, args) = call_path(e)?;
    let mac = |toks: proc_macro2::TokenStream| syn::parse2::<syn::Expr>(quote::quote!(vec![#toks])).ok();
    match path.as_str() {
        "alloc::vec::from_elem" | "std::vec::from_elem" if args.len() == 2 => {
            let (x, n) = (&args[0], &args[1]);
            mac(quote::quote!(#x; #n))
        }
        "alloc::vec::Vec::new" | "std::vec::Vec::new" if args.is_empty() => syn::parse2(quote::quote!(Vec::new())).ok(),
        "into_vec" if args.len() == 1 => {
            // `<[_]>::into_vec(...)`: the path has a `<[_]>` qself, so only `into_vec` is left
            let inner = match call_path(&args[0]) {
                Some((p, a)) if (p.ends_with("box_new") || p.ends_with("Box::new")) && a.len() == 1 => a[0].clone(),
                _ => return None,
            };
            let syn::Expr::Array(arr) = inner else { return None };
            let elems = &arr.elems;
            mac(quote::quote!(#elems))
        }
        _ => None,
    }
}

fn print_item(it: &syn::Item) -> String {
    let mut it = it.clone();
    syn::visit_mut::VisitMut::visit_item_mut(&mut DropEmpty, &mut it);
    prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items: vec![it] }).trim_end().to_string()
}

fn print_impl_item(head_impl: &syn::ItemImpl, ii: &syn::ImplItem) -> String {
    let mut im = head_impl.clone();
    im.attrs.clear();
    let mut ii = ii.clone();
    syn::visit_mut::VisitMut::visit_impl_item_mut(&mut DropEmpty, &mut ii);
    im.items = vec![ii];
    let txt = prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items: vec![syn::Item::Impl(im)] });
    let lines: Vec<&str> = txt.trim_end().lines().collect();
    if lines.len() < 2 {
        return String::new();
    }
    lines[1..lines.len() - 1].iter().map(|l| l.strip_prefix("    ").unwrap_or(l)).collect::<Vec<_>>().join("\n")
}

fn strip_doc_like(attrs: &mut Vec<syn::Attribute>) {
    attrs.retain(|a| {
        let p = a.path().to_token_stream().to_string().replace(' ', "");
        !(p == "doc" || p.starts_with("verus") || p.starts_with("verifier") || p == "allow" || p == "expect" || p == "warn")
    });
}

#[derive(Default)]
struct KItems {
    /// key -> (printed text, normalized attrs, the item's impl header if any)
    text: BTreeMap<String, (String, String)>,
    /// impl header key -> printed impl (no items), to create new impl blocks
    impls: BTreeMap<String, syn::ItemImpl>,
}

fn k_items(items: &[syn::Item], path: &str, out: &mut KItems) {
    for it in items {
        match it {
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    k_items(inner, &format!("{path}{}::", m.ident), out);
                }
            }
            syn::Item::Impl(im) => {
                let head = impl_head(im);
                let hk = format!("{path}{head} {{header}}");
                let mut bare = im.clone();
                strip_doc_like(&mut bare.attrs);
                bare.items.clear();
                out.impls.entry(hk).or_insert(bare.clone());
                for ii in &im.items {
                    let (k, n) = match ii {
                        syn::ImplItem::Fn(f) => ("fn", f.sig.ident.to_string()),
                        syn::ImplItem::Const(c) => ("const", c.ident.to_string()),
                        syn::ImplItem::Type(t) => ("type", t.ident.to_string()),
                        _ => continue,
                    };
                    let mut ii = ii.clone();
                    let attrs = match &mut ii {
                        syn::ImplItem::Fn(f) => {
                            strip_doc_like(&mut f.attrs);
                            f.attrs.iter().map(|a| a.to_token_stream().to_string()).collect::<Vec<_>>().join(" ")
                        }
                        syn::ImplItem::Const(c) => {
                            strip_doc_like(&mut c.attrs);
                            String::new()
                        }
                        _ => String::new(),
                    };
                    out.text.insert(format!("{path}{head} {k} {n}"), (print_impl_item(&bare, &ii), attrs));
                }
            }
            other => {
                let Some((kind, name)) = item_kind_name(other) else { continue };
                let mut o = other.clone();
                Normalize.visit_item_mut(&mut o);
                // Normalize drops visibility for fns/consts/statics (for comparison); keep it here
                match (&mut o, other) {
                    (syn::Item::Fn(a), syn::Item::Fn(b)) => a.vis = b.vis.clone(),
                    (syn::Item::Const(a), syn::Item::Const(b)) => a.vis = b.vis.clone(),
                    (syn::Item::Static(a), syn::Item::Static(b)) => a.vis = b.vis.clone(),
                    _ => {}
                }
                let attrs = match &o {
                    syn::Item::Fn(f) => f.attrs.iter().map(|a| a.to_token_stream().to_string()).collect::<Vec<_>>().join(" "),
                    _ => String::new(),
                };
                out.text.insert(format!("{path}{kind} {name}"), (print_item(&o), attrs));
            }
        }
    }
}

struct Edit {
    start: usize,
    end: usize,
    text: String,
}

fn line_start(src: &str, at: usize) -> usize {
    src[..at].rfind('\n').map(|i| i + 1).unwrap_or(0)
}

fn indent_at(src: &str, at: usize) -> String {
    src[line_start(src, at)..].chars().take_while(|c| *c == ' ' || *c == '\t').collect()
}

fn reindent(text: &str, indent: &str) -> String {
    text.lines().enumerate().map(|(i, l)| if i == 0 || l.is_empty() { l.to_string() } else { format!("{indent}{l}") }).collect::<Vec<_>>().join("\n")
}

/// Start of the item after its outer attributes (so doc comments and attributes stay).
fn after_attrs(src: &str, attrs: &[syn::Attribute], item_start: usize) -> usize {
    match attrs.iter().filter(|a| matches!(a.style, syn::AttrStyle::Outer)).last() {
        Some(a) => {
            let (_, e) = crate::krate::span_range(src, a.span());
            // first non-whitespace after the attribute (handles `///` comments too)
            let rest = &src[e..];
            e + (rest.len() - rest.trim_start().len())
        }
        None => item_start,
    }
}

pub fn splice(pristine: &Path, lifted: &Path, cand: &Path, pkg: &str, pkg_dir: &str, lib_rel: &str, out: &Path, timeout: Duration) -> Value {
    let (lf, kf) = match (expand(lifted, pkg, timeout), expand(cand, pkg, timeout)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(e), _) | (_, Err(e)) => return json!({ "ok": false, "error": e }),
    };
    let base = items_map(&lf);
    let now = items_map(&kf);
    let changed: BTreeSet<String> = base.iter().filter(|(k, v)| now.get(*k).map(|n| n != *v).unwrap_or(false)).map(|(k, _)| k.clone()).collect();
    let mut added: BTreeSet<String> = now.keys().filter(|k| !base.contains_key(*k)).cloned().collect();
    let removed: BTreeSet<String> = base.keys().filter(|k| !now.contains_key(*k)).cloned().collect();
    let mut kit = KItems::default();
    k_items(&kf.items, "", &mut kit);

    let root = pristine.join(pkg_dir).join(lib_rel);
    let files = module_files(&root);
    let mut written: Vec<String> = vec![];
    let mut placed: BTreeSet<String> = BTreeSet::new();
    let mut problems: Vec<String> = vec![];
    for (file, mpath) in &files {
        let Ok(src) = std::fs::read_to_string(file) else { continue };
        let Ok(f) = syn::parse_file(&src) else {
            problems.push(format!("{}: does not parse", file.display()));
            continue;
        };
        let mut edits: Vec<Edit> = vec![];
        // walk items of this file, but only those in this module (inline mods included, file mods excluded)
        fn walk(src: &str, items: &[syn::Item], path: &str, ctx: &mut Ctx) {
            for it in items {
                match it {
                    syn::Item::Mod(m) => {
                        if let Some((_, inner)) = &m.content {
                            let sub = format!("{path}{}::", m.ident);
                            walk(src, inner, &sub, ctx);
                            // added items of this inline module go before its closing brace
                            let (_, e) = crate::krate::span_range(src, m.span());
                            ctx.module_ends.push((sub, e.saturating_sub(1)));
                        }
                    }
                    syn::Item::Impl(im) => {
                        let head = impl_head(im);
                        let hk = format!("{path}{head} {{header}}");
                        let (_, iend) = crate::krate::span_range(src, im.span());
                        ctx.impl_ends.entry(hk.clone()).or_insert(iend.saturating_sub(1));
                        for ii in &im.items {
                            let (k, n, attrs) = match ii {
                                syn::ImplItem::Fn(f) => ("fn", f.sig.ident.to_string(), &f.attrs),
                                syn::ImplItem::Const(c) => ("const", c.ident.to_string(), &c.attrs),
                                syn::ImplItem::Type(t) => ("type", t.ident.to_string(), &t.attrs),
                                _ => continue,
                            };
                            let key = format!("{path}{head} {k} {n}");
                            let (s, e) = crate::krate::span_range(src, ii.span());
                            ctx.visit(src, key, attrs, s, e);
                        }
                    }
                    other => {
                        let Some((kind, name)) = item_kind_name(other) else { continue };
                        let attrs: &[syn::Attribute] = match other {
                            syn::Item::Fn(f) => &f.attrs,
                            syn::Item::Const(c) => &c.attrs,
                            syn::Item::Static(s) => &s.attrs,
                            syn::Item::Struct(s) => &s.attrs,
                            syn::Item::Enum(e) => &e.attrs,
                            syn::Item::Union(u) => &u.attrs,
                            syn::Item::Type(t) => &t.attrs,
                            syn::Item::Trait(t) => &t.attrs,
                            _ => &[],
                        };
                        let key = format!("{path}{kind} {name}");
                        let (s, e) = crate::krate::span_range(src, other.span());
                        if ctx.changed.contains(&key) {
                            ctx.last_changed.insert(path.to_string(), e);
                        }
                        ctx.visit(src, key, attrs, s, e);
                    }
                }
            }
        }
        struct Ctx<'a> {
            changed: &'a BTreeSet<String>,
            removed: &'a BTreeSet<String>,
            kit: &'a KItems,
            edits: &'a mut Vec<Edit>,
            placed: &'a mut BTreeSet<String>,
            impl_ends: BTreeMap<String, usize>,
            module_ends: Vec<(String, usize)>,
            /// module path -> end of the last changed free item there (where added items go)
            last_changed: BTreeMap<String, usize>,
        }
        impl Ctx<'_> {
            fn visit(&mut self, src: &str, key: String, attrs: &[syn::Attribute], s: usize, e: usize) {
                if self.removed.contains(&key) {
                    // delete the item with its attributes and the line it sat on
                    let ls = line_start(src, s);
                    let mut end = e;
                    if src[end..].starts_with('\n') {
                        end += 1;
                    }
                    self.edits.push(Edit { start: ls, end, text: String::new() });
                    self.placed.insert(key);
                } else if self.changed.contains(&key) {
                    if let Some((txt, kattrs)) = self.kit.text.get(&key) {
                        let mut orig_attrs: Vec<syn::Attribute> = attrs.to_vec();
                        strip_doc_like(&mut orig_attrs);
                        let oattrs = orig_attrs.iter().map(|a| a.to_token_stream().to_string()).collect::<Vec<_>>().join(" ");
                        // keep the original's own attributes and doc comments when the
                        // candidate kept the same attributes; else print the candidate's
                        let (start, body) = if &oattrs == kattrs {
                            let st = after_attrs(src, attrs, s);
                            // drop the printed attributes from the candidate's text
                            let t: Vec<&str> = txt.lines().collect();
                            let skip = t.iter().take_while(|l| l.trim_start().starts_with("#[")).count();
                            (st, t[skip..].join("\n"))
                        } else {
                            (after_attrs(src, &attrs.iter().filter(|a| a.path().is_ident("doc")).cloned().collect::<Vec<_>>(), s), txt.clone())
                        };
                        let ind = indent_at(src, start);
                        self.edits.push(Edit { start, end: e, text: reindent(&body, &ind) });
                        self.placed.insert(key);
                    }
                }
            }
        }
        let mut ctx = Ctx { changed: &changed, removed: &removed, kit: &kit, edits: &mut edits, placed: &mut placed, impl_ends: BTreeMap::new(), module_ends: vec![], last_changed: BTreeMap::new() };
        walk(&src, &f.items, mpath, &mut ctx);
        // added items: methods into an impl with the same header in this file; free items at
        // the end of their module
        let impl_ends = ctx.impl_ends.clone();
        let module_ends = ctx.module_ends.clone();
        let last_changed = ctx.last_changed.clone();
        drop(ctx);
        let mut adds: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        for a in added.clone() {
            let Some((txt, _)) = kit.text.get(&a) else { continue };
            let (in_impl, prefix) = match a.find(" fn ").or_else(|| a.find(" const ")).or_else(|| a.find(" type ")) {
                Some(i) if a[..i].contains("impl") => (true, a[..i].to_string()),
                _ => (false, String::new()),
            };
            if in_impl {
                let hk = format!("{prefix} {{header}}");
                if let Some(&pos) = impl_ends.get(&hk) {
                    let ind = format!("{}    ", indent_at(&src, pos));
                    adds.entry(pos).or_default().push(format!("\n{ind}{}\n{}", reindent(txt, &ind), indent_at(&src, pos)));
                    added.remove(&a);
                    placed.insert(a);
                }
            } else {
                // key "a::b::fn name": the module is everything before the last `::` of the
                // part before the name ("a::b::"; "" for the crate root)
                let mod_of = |k: &str| -> String {
                    let pre = &k[..k.rfind(' ').unwrap_or(0)];
                    match pre.rfind("::") {
                        Some(i) => pre[..i + 2].to_string(),
                        None => String::new(),
                    }
                };
                let m = mod_of(&a);
                if let Some(&pos) = last_changed.get(&m) {
                    let ind = indent_at(&src, line_start(&src, pos));
                    adds.entry(pos).or_default().push(format!("\n\n{ind}{}", reindent(txt, &ind)));
                    added.remove(&a);
                    placed.insert(a);
                } else if m == *mpath {
                    adds.entry(src.len()).or_default().push(format!("\n{txt}\n"));
                    added.remove(&a);
                    placed.insert(a);
                } else if let Some((_, pos)) = module_ends.iter().find(|(p, _)| *p == m) {
                    let ind = format!("{}    ", indent_at(&src, *pos));
                    adds.entry(*pos).or_default().push(format!("\n{ind}{}\n{}", reindent(txt, &ind), indent_at(&src, *pos)));
                    added.remove(&a);
                    placed.insert(a);
                }
            }
        }
        // new impl blocks for added methods whose impl header doesn't exist in this module
        for a in added.clone() {
            let Some(i) = a.find(" fn ") else { continue };
            let prefix = &a[..i];
            let hk = format!("{prefix} {{header}}");
            let Some(bare) = kit.impls.get(&hk) else { continue };
            let mpre = prefix.split("impl").next().unwrap_or("");
            if mpre != mpath {
                continue;
            }
            let mut im = bare.clone();
            let methods: Vec<String> = added.iter().filter(|x| x.starts_with(&format!("{prefix} fn "))).cloned().collect();
            let _ = &mut im;
            let mut body = String::new();
            for m in &methods {
                if let Some((t, _)) = kit.text.get(m) {
                    body.push_str(&reindent(&format!("    {t}"), "    "));
                    body.push('\n');
                }
            }
            let head_txt = print_item(&syn::Item::Impl(bare.clone()));
            let head_line = head_txt.lines().next().unwrap_or("").trim_end_matches('}').trim_end().trim_end_matches('{').trim_end().to_string();
            adds.entry(src.len()).or_default().push(format!("\n{head_line} {{\n{body}}}\n"));
            for m in methods {
                added.remove(&m);
                placed.insert(m);
            }
        }
        for (pos, texts) in adds {
            edits.push(Edit { start: pos, end: pos, text: texts.join("") });
        }
        if edits.is_empty() {
            continue;
        }
        edits.sort_by(|a, b| b.start.cmp(&a.start).then(b.end.cmp(&a.end)));
        let mut s = src.clone();
        for e in &edits {
            s.replace_range(e.start..e.end, &e.text);
        }
        if let Err(e) = syn::parse_file(&s) {
            problems.push(format!("{}: spliced file does not parse: {e}", file.display()));
            continue;
        }
        let rel = file.strip_prefix(pristine).unwrap_or(file).to_path_buf();
        let dst = out.join(&rel);
        if let Some(p) = dst.parent() {
            let _ = std::fs::create_dir_all(p);
        }
        if let Err(e) = std::fs::write(&dst, s) {
            problems.push(format!("{}: {e}", dst.display()));
        }
        written.push(rel.to_string_lossy().to_string());
    }
    let wanted: BTreeSet<String> = changed.iter().chain(&removed).filter(|k| !k.ends_with("{header}")).cloned().chain(now.keys().filter(|k| !base.contains_key(*k)).cloned()).collect();
    // a new impl block's header is placed when its items are: it has no text of its own
    let mut missing: Vec<String> = wanted.into_iter().filter(|k| !placed.contains(k)).collect();
    let item_missing = |pre: &str, m: &[String]| m.iter().any(|k| !k.ends_with("{header}") && k.starts_with(&format!("{pre} ")));
    let snapshot = missing.clone();
    missing.retain(|k| match k.strip_suffix(" {header}") {
        Some(pre) => item_missing(pre, &snapshot) || !placed.iter().any(|p| p.starts_with(&format!("{pre} "))),
        None => true,
    });
    if !missing.is_empty() {
        problems.push(format!("could not place these changes in the original files: {missing:?}"));
    }
    json!({ "ok": problems.is_empty(), "problems": problems, "files": written })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vfns(src: &str) -> Vec<VFn> {
        verus_fns_in(src, "lib.rs").unwrap()
    }

    const SRC: &str = r#"
verus! {
pub struct A { x: u64, y: u64 }
impl View for A { type V = (u64, u64); closed spec fn view(&self) -> (u64, u64) { (self.y, self.x) } }
pub struct B { x: u64, y: u64 }
impl View for B { type V = u64; closed spec fn view(&self) -> u64 { self.x } }
pub struct C { x: u64 }
impl View for C { type V = C; open spec fn view(&self) -> C { *self } }
impl B {
    pub fn bump(&mut self) ensures final(self)@ == old(self)@ { }
    pub fn bump2(&mut self) ensures final(self) == *old(self) { }
}
}
"#;

    #[test]
    fn lossless_views() {
        let vs = vfns(SRC);
        let mut fields = BTreeMap::new();
        fields.insert("A".to_string(), vec!["x".to_string(), "y".to_string()]);
        fields.insert("B".to_string(), vec!["x".to_string(), "y".to_string()]);
        fields.insert("C".to_string(), vec!["x".to_string()]);
        let v = views_of_with(&vs, &fields);
        assert_eq!(v.get("A"), Some(&true), "tuple of all fields (any order) is lossless");
        assert_eq!(v.get("B"), Some(&false), "a view dropping `y` is lossy");
        assert_eq!(v.get("C"), Some(&true), "*self is lossless");
    }

    #[test]
    fn view_pins_through_lossy_views_are_rejected() {
        let vs = vfns(SRC);
        let mut fields = BTreeMap::new();
        fields.insert("B".to_string(), vec!["x".to_string(), "y".to_string()]);
        let views = views_of_with(&vs, &fields);
        let bump = vs.iter().find(|v| v.name == "bump").unwrap();
        let bump2 = vs.iter().find(|v| v.name == "bump2").unwrap();
        let owner = Some("B".to_string());
        assert_eq!(lossy_view_problems(&views, &bump.item, &owner, "B::bump", &BTreeSet::new()).len(), 1);
        assert!(lossy_view_problems(&views, &bump2.item, &owner, "B::bump2", &BTreeSet::new()).is_empty(), "a concrete pin is fine");
        let refined: BTreeSet<String> = ["B".to_string()].into();
        assert!(lossy_view_problems(&views, &bump.item, &owner, "B::bump", &refined).is_empty(), "allowed when B's layout changed");
    }

    #[test]
    fn ghost_fold_restores_plain_code() {
        // what rustc's erasure of a lifted shim + traced copy looks like
        let erased = r#"
            impl Counter {
                pub fn record(&self, x: u32) -> u32 { self.record_vopt_traced(x, ::vstd::prelude::Tracked::assume_new_fallback(|| panic!())) }
                fn record_vopt_traced(&self, x: u32, verus_tmp_t: Tracked<&mut Trace>) -> u32 {
                    let h = self.hits.vopt_load(Ordering::Relaxed, ::vstd::prelude::Tracked::assume_new_fallback(|| panic!()));
                    self.hits.vopt_store(h + 1, Ordering::Release, ::vstd::prelude::Tracked::assume_new_fallback(|| panic!()));
                    helper_vopt_traced(x);
                    h
                }
            }
        "#;
        let plain = r#"
            impl Counter {
                pub fn record(&self, x: u32) -> u32 {
                    let h = self.hits.load(Ordering::Relaxed);
                    self.hits.store(h + 1, Ordering::Release);
                    helper(x);
                    h
                }
            }
        "#;
        let mut f = syn::parse_file(erased).unwrap();
        crate::krate::ghost_fold(&mut f);
        let g = syn::parse_file(plain).unwrap();
        assert_eq!(f.to_token_stream().to_string(), g.to_token_stream().to_string());
    }

    #[test]
    fn ghost_fold_keeps_non_shims() {
        // a body that does more than forward to the traced copy is not folded (the diff will flag it)
        let src = "fn f(x: u32) -> u32 { let y = 1; f_vopt_traced(x) } fn f_vopt_traced(x: u32) -> u32 { x }";
        let mut f = syn::parse_file(src).unwrap();
        crate::krate::ghost_fold(&mut f);
        assert_eq!(f.items.len(), 2);
    }

    #[test]
    fn mir_lines() {
        let a = "        _3 = Atomic::<u32>::store(copy _1, const 3_u32, move _4) -> [return: bb1, unwind continue]; // scope 0 at src/lib.rs:52:5: 52:54";
        assert_eq!(mir_atomic_call(a, &["new"]), Some(("Atomic::store".to_string(), "src/lib.rs".to_string(), 52)));
        let b = "        _8 = core::slice::<impl [u8]>::swap(copy _2, const 0_usize, const 1_usize) -> [return: bb3, unwind continue]; // scope 0 at src/lib.rs:53:22: 53:34";
        assert_eq!(mir_atomic_call(b, &["new"]), None);
        let c = "        _1 = Atomic::<u32>::new(const 0_u32) -> [return: bb1, unwind continue]; // scope 0 at src/lib.rs:9:5: 9:20";
        assert_eq!(mir_atomic_call(c, &["new"]), None);
        let d = "        _2 = std::sync::atomic::fence(move _3) -> [return: bb1, unwind continue]; // scope 0 at src/x.rs:4:5: 4:30";
        assert_eq!(mir_atomic_call(d, &["new"]).map(|x| x.0), Some("fence".to_string()));
    }

    #[test]
    fn test_code_is_collected() {
        let t = test_items("fn a() {}\n#[cfg(test)]\nmod tests { #[test] fn t() {} }\n#[test]\nfn u() {}\n");
        assert_eq!(t.len(), 2);
    }

    #[test]
    fn module_tree_follows_mod_decls() {
        let d = std::env::temp_dir().join(format!("vlab-modtree-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("src/a")).unwrap();
        std::fs::write(d.join("src/lib.rs"), "mod a; mod b; mod inline { pub fn f() {} }").unwrap();
        std::fs::write(d.join("src/a/mod.rs"), "mod c;").unwrap();
        std::fs::write(d.join("src/a/c.rs"), "").unwrap();
        std::fs::write(d.join("src/b.rs"), "").unwrap();
        let mut got: Vec<String> = module_files(&d.join("src/lib.rs")).into_iter().map(|(_, p)| p).collect();
        got.sort();
        assert_eq!(got, vec!["", "a::", "a::c::", "b::"]);
        let _ = std::fs::remove_dir_all(&d);
    }

    #[test]
    fn float_fneg_erases_to_minus() {
        let mut f = syn::parse_file("fn f(x: f64, y: f64) -> f64 { let a = vopt_fneg(y); crate::vopt_ieee64::vopt_fneg(x + y) * a }").unwrap();
        crate::krate::ghost_fold(&mut f);
        let g = syn::parse_file("fn f(x: f64, y: f64) -> f64 { let a = -y; -(x + y) * a }").unwrap();
        assert_eq!(f.to_token_stream().to_string(), g.to_token_stream().to_string());
    }

    #[test]
    fn float_pins() {
        use crate::verus::{pins, FLOAT_TOLERANCE};
        use std::sync::atomic::Ordering::Relaxed;
        let outs = vec!["r".to_string()];
        assert!(pins("same(r, fadd(fmul(a, b), c))", "r", &outs));
        assert!(!pins("same(r, fadd(r, c))", "r", &outs));
        assert!(!pins("same(a, r)", "r", &outs));
        assert!(pins("same32(r, fdiv32(a, b))", "r", &outs));
        let bound = "rabs(fval(r) - (fval(a) + fval(b))) <= U() * rabs(fval(a) + fval(b))";
        FLOAT_TOLERANCE.store(false, Relaxed);
        assert!(!pins(bound, "r", &outs));
        FLOAT_TOLERANCE.store(true, Relaxed);
        assert!(pins(bound, "r", &outs));
        assert!(!pins("rabs(fval(r) - fval(a)) <= rabs(fval(r))", "r", &outs));
        // sequences of floats
        let d = vec!["dst".to_string()];
        assert!(pins("same_seq32(final(dst)@, norm32(src@, alpha@))", "dst", &d));
        assert!(!pins("same_seq32(final(dst)@, norm32(final(dst)@, alpha@))", "dst", &d));
        assert!(!pins("same_seq32(src@, final(dst)@)", "dst", &d));
        // an intermediate value within a bound, the rest exact
        let w = "exists|s: f32| rabs32(fval32(s) - sumsq(src@)) <= B(src@) && same_seq32(final(dst)@, rest32(src@, alpha@, s))";
        assert!(pins(w, "dst", &d));
        assert!(pins("exists|s: f32| (rabs32(fval32(s) - E(x)) <= B(x) && exists|t: f32| rabs32(fval32(t) - F(x, s)) <= C(x) && same32(r, g32(s, t)))", "r", &outs));
        assert!(!pins("exists|s: f32| rabs32(fval32(s) - sumsq(final(dst)@)) <= B(src@) && same_seq32(final(dst)@, rest32(src@, alpha@, s))", "dst", &d), "E mentions the output");
        assert!(!pins("exists|s: f32| rabs32(fval32(s) - s) <= B(src@) && same_seq32(final(dst)@, rest32(src@, alpha@, s))", "dst", &d), "E mentions the witness");
        assert!(!pins("exists|s: f32| rabs32(fval32(s) - E(x)) <= B(x) && same_seq32(final(dst)@, final(dst)@)", "dst", &d), "rest mentions the output");
        assert!(!pins("exists|s: f32| rabs32(fval32(s) - E(x)) <= B(x) || same_seq32(final(dst)@, rest32(s))", "dst", &d), "needs &&");
        // a conditional restriction: bound for regular inputs, exact otherwise
        let c = "exists|s: f32| (if reg(src@, n) { fin32(s) && !neg32(s) && rabs32(fval32(s) - sq(src@)) <= err(src@) && (sq(src@) == 0 as real ==> same32(s, 0.0f32)) } else { same32(s, ord(src@)) }) && same_seq32(final(dst)@, res(src@, s))";
        assert!(pins(c, "dst", &d));
        assert!(pins("exists|s: f32| (if a(x) { same32(s, e(x)) } else if b(x) { rabs32(fval32(s) - e(x)) <= k(x) } else { same32(s, f(x)) }) && same32(r, g(s))", "r", &outs));
        assert!(!pins("exists|s: f32| (if reg(src@) { rabs32(fval32(s) - sq(src@)) <= err(src@) } else { fin32(s) }) && same_seq32(final(dst)@, res(src@, s))", "dst", &d), "else branch leaves s free");
        assert!(!pins("exists|s: f32| (if reg(src@) { rabs32(fval32(s) - sq(src@)) <= err(src@) }) && same_seq32(final(dst)@, res(src@, s))", "dst", &d), "no else");
        assert!(!pins("exists|s: f32| (reg(src@) ==> rabs32(fval32(s) - sq(src@)) <= err(src@)) && same_seq32(final(dst)@, res(src@, s))", "dst", &d), "implication leaves s free");
        assert!(!pins("exists|s: f32| (if reg(final(dst)@) { same32(s, e(x)) } else { same32(s, f(x)) }) && same_seq32(final(dst)@, res(src@, s))", "dst", &d), "condition mentions the output");
        assert!(!pins("exists|s: f32| fin32(s) && same_seq32(final(dst)@, res(src@, s))", "dst", &d), "fin alone leaves s free");
        assert!(!pins("exists|s: f32| same32(s, e(x)) && same32(final(dst)@[0], s) && same_seq32(final(dst)@, res(src@, s))", "dst", &d), "side conjunct mentions the output");
        assert!(!pins("exists|s: f32| same32(s, e(x)) && exists|t: f32| fin32(t) && same32(r, g(s, t))", "r", &outs), "t is free");
        FLOAT_TOLERANCE.store(false, Relaxed);
        assert!(!pins(w, "dst", &d), "bounds need --float-tolerance");
        assert!(!pins(c, "dst", &d));
    }
}