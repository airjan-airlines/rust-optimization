//! Deterministic black boxes ("pure boxes").
//!
//! A plain black box is an unchanged crate fn marked `#[verifier::external_body]` with no
//! contract: Verus knows nothing about its result, not even that two calls with the same input
//! agree. A pure box adds exactly one fact, determinism:
//!
//! ```ignore
//! pub uninterp spec fn vopt_box_ln_gamma(x: f64) -> f64;
//! #[verifier::external_body]
//! pub fn ln_gamma(x: f64) -> (r: f64)
//!     ensures canon(r) == canon(vopt_box_ln_gamma(canon(x))) { ..unchanged.. }
//! ```
//!
//! `vopt_box_ln_gamma` is an opaque spec fn (no definition, no axioms), so the only thing a proof
//! can use is that equal inputs give equal outputs, NaNs counted equal (`canon`), as for the
//! library black boxes in the IEEE model (Rust does not fix the bits of a NaN result). That is true of any fn whose result depends
//! only on its arguments, which `purity_problems` checks conservatively: scalar parameters and
//! result, no `self`, no generics, no `&mut`, no unsafe, no mutable or interior-mutable statics,
//! no I/O, time, randomness or threads, and every crate fn it calls (transitively) passes the
//! same checks. The box's code itself is not verified and must stay identical in the candidate
//! (checked with the other black boxes).

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const PREFIX: &str = "vopt_box_";

const SCALARS: &[&str] = &["f64", "f32", "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize", "bool", "char"];

/// Identifiers that make a fn's result depend on more than its arguments (or on nothing
/// deterministic at all). Conservative: a false alarm only means the fn cannot be a pure box.
const IMPURE: &[&str] = &[
    "unsafe", "Cell", "RefCell", "UnsafeCell", "OnceCell", "OnceLock", "LazyLock", "LazyCell", "Lazy", "lazy_static",
    "Mutex", "RwLock", "Condvar", "thread_local", "Rc", "Arc", "rand", "random", "thread_rng", "getrandom", "Instant",
    "SystemTime", "asm", "global_asm", "println", "print", "eprintln", "eprint", "dbg", "File", "stdin", "stdout",
    "stderr", "HashMap", "HashSet", "RandomState", "ptr", "transmute", "addr_of", "addr_of_mut",
];
/// Float operations whose result depends on a NaN's sign or payload.
const NAN_BITS: &[&str] = &["to_bits", "copysign", "is_sign_negative", "is_sign_positive", "signum", "hypot", "to_le_bytes", "to_be_bytes", "to_ne_bytes", "total_cmp"];
const STD_IMPURE_MODS: &[&str] = &["fs", "net", "process", "env", "io", "thread", "time", "sync", "cell", "ptr", "os", "hash"];

pub fn box_name(owner: &Option<String>, name: &str) -> String {
    match owner {
        Some(o) => format!("{PREFIX}{o}_{name}"),
        None => format!("{PREFIX}{name}"),
    }
}

fn toks<T: ToTokens>(t: &T) -> String {
    t.to_token_stream().to_string()
}

fn is_scalar_ty(ty: &str) -> bool {
    let t = ty.replace(' ', "");
    if let Some(inner) = t.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        return !inner.is_empty() && inner.split(',').filter(|s| !s.is_empty()).all(|s| SCALARS.contains(&s));
    }
    SCALARS.contains(&t.as_str())
}

/// Parameter (name, type) pairs and the named return, if the signature is box-shaped.
pub fn box_signature(f: &verus_syn::ItemFn) -> Result<(Vec<(String, String)>, String, String), String> {
    use verus_syn::{FnArg, FnArgKind, Pat, ReturnType};
    if !f.sig.generics.params.is_empty() {
        return Err("a pure box may not be generic".into());
    }
    let mut ps = vec![];
    for a in &f.sig.inputs {
        let FnArg { kind, .. } = a;
        match kind {
            FnArgKind::Receiver(_) => return Err("a pure box may not take `self`".into()),
            FnArgKind::Typed(pt) => {
                let Pat::Ident(pi) = &*pt.pat else { return Err("pure box parameters must be plain names".into()) };
                if pi.by_ref.is_some() || pi.mutability.is_some() {
                    return Err("pure box parameters must be plain names".into());
                }
                let ty = toks(&pt.ty);
                if !is_scalar_ty(&ty) {
                    return Err(format!("pure box parameter `{}: {ty}`: only scalar parameters (numbers, bool, char) are allowed", pi.ident));
                }
                ps.push((pi.ident.to_string(), ty));
            }
        }
    }
    let ReturnType::Type(_, _, Some(pat), ty) = &f.sig.output else {
        return Err("a pure box needs a named return value, e.g. `-> (r: f64)`".into());
    };
    let rty = toks(ty);
    if !SCALARS.contains(&rty.replace(' ', "").as_str()) {
        return Err(format!("pure box result `{rty}`: only a scalar (a number, bool or char) is allowed"));
    }
    Ok((ps, toks(&pat.1), rty))
}

/// Shape problems of a black box that has a contract (empty = a valid pure box).
pub fn shape_problems(f: &verus_syn::ItemFn, owner: &Option<String>, label: &str, decls: &BTreeMap<String, verus_syn::ItemFn>) -> Vec<String> {
    let mut out = vec![];
    let sp = crate::verus::entry_spec(f);
    let bad = |m: String| format!("`{label}`: {m}");
    if !sp.requires.is_empty() {
        out.push(bad("a black box may not have `requires` (it would be an unchecked assumption)".into()));
    }
    let (ps, ret, rty) = match box_signature(f) {
        Ok(x) => x,
        Err(e) => return vec![bad(e)],
    };
    let bn = box_name(owner, &f.sig.ident.to_string());
    let canon = |ty: &str, e: &str| match ty.replace(' ', "").as_str() {
        "f64" => format!("canon({e})"),
        "f32" => format!("canon32({e})"),
        _ => e.to_string(),
    };
    let args = ps.iter().map(|p| canon(&p.1, &p.0)).collect::<Vec<_>>().join(", ");
    let want = format!("{} == {}", canon(&rty, &ret), canon(&rty, &format!("{bn}({args})")));
    // paths are allowed on `canon` and on the box: `crate::vopt_ieee64::canon(..)`, `crate::m::vopt_box_f(..)`
    let norm = |s: &str| strip_paths(&s.replace(' ', ""), &["canon32(", "canon(", PREFIX]);
    if sp.ensures.len() != 1 || norm(&sp.ensures[0]) != norm(&want) {
        out.push(bad(format!("a black box's only allowed contract is `ensures {want}` (determinism); found `ensures {}`", sp.ensures.join(", "))));
        return out;
    }
    match decls.get(&bn) {
        None => out.push(bad(format!("missing `pub uninterp spec fn {bn}({}) -> {rty};`", ps.iter().map(|p| format!("{}: {}", p.0, p.1)).collect::<Vec<_>>().join(", ")))),
        Some(d) => {
            let dts: Vec<String> = d.sig.inputs.iter().map(|a| match &a.kind {
                verus_syn::FnArgKind::Typed(pt) => norm(&toks(&pt.ty)),
                _ => "self".into(),
            }).collect();
            let drt = match &d.sig.output {
                verus_syn::ReturnType::Type(_, _, _, ty) => norm(&toks(&**ty)),
                _ => "()".into(),
            };
            if dts != ps.iter().map(|p| norm(&p.1)).collect::<Vec<_>>() || drt != norm(&rty) {
                out.push(bad(format!("`{bn}` must take exactly the box's parameter types and return its result type")));
            }
        }
    }
    out
}

/// Drop `a::b::` path qualifiers right before any of `names` (spaces already removed).
fn strip_paths(s: &str, names: &[&str]) -> String {
    let mut out = String::new();
    let mut i = 0;
    let b = s.as_bytes();
    while i < s.len() {
        let is_ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
        if (i == 0 || !is_ident(b[i - 1])) && is_ident(b[i]) {
            // a path a::b::...::name starting here?
            let mut j = i;
            let mut last_seg = i;
            while j < s.len() {
                let mut k = j;
                while k < s.len() && is_ident(b[k]) {
                    k += 1;
                }
                if k + 1 < s.len() && &s[k..k + 2] == "::" {
                    j = k + 2;
                    last_seg = j;
                } else {
                    break;
                }
            }
            if last_seg > i && names.iter().any(|n| s[last_seg..].starts_with(n)) {
                i = last_seg;
                continue;
            }
        }
        out.push(b[i] as char);
        i += 1;
    }
    out
}

/// `vopt_box_*` spec fns: each must be an `uninterp` declaration with no body (anything else
/// could give the opaque function a meaning the real code does not have).
pub fn decl_problems(decls: &BTreeMap<String, verus_syn::ItemFn>) -> Vec<String> {
    let mut out = vec![];
    for (n, d) in decls {
        let t = toks(d);
        let has_body = !d.block.stmts.is_empty() || t.trim_end().ends_with('}');
        if !t.split_whitespace().any(|w| w == "uninterp") || has_body || !d.sig.generics.params.is_empty() {
            out.push(format!("`{n}`: a `{PREFIX}*` fn must be a bodiless `uninterp spec fn` declaration"));
        }
        if !matches!(d.sig.mode, verus_syn::FnMode::Spec(_)) {
            out.push(format!("`{n}`: a `{PREFIX}*` fn must be a `spec fn`"));
        }
    }
    out
}

// ------------------------------------------------------------------ purity

/// Every fn body and static in the crate, by name (over-approximate: a name maps to all fns
/// with that name, so a method call `.foo(..)` checks every `foo`).
#[derive(Default)]
pub struct CrateIndex {
    bodies: BTreeMap<String, Vec<TokenStream>>,
    statics: BTreeMap<String, (bool, String)>, // name -> (mut, type)
}

impl CrateIndex {
    pub fn build(pdir: &Path, rs_files: &[std::path::PathBuf]) -> Self {
        let mut ix = CrateIndex::default();
        for p in rs_files {
            let Ok(src) = std::fs::read_to_string(p) else { continue };
            let Ok(f) = syn::parse_file(&src) else { continue };
            ix.walk(&f.items);
        }
        let _ = pdir;
        ix
    }
    fn walk(&mut self, items: &[syn::Item]) {
        for it in items {
            match it {
                syn::Item::Fn(f) => self.add(&f.sig.ident.to_string(), f.block.to_token_stream()),
                syn::Item::Impl(im) => {
                    for ii in &im.items {
                        if let syn::ImplItem::Fn(m) = ii {
                            self.add(&m.sig.ident.to_string(), m.block.to_token_stream());
                        }
                    }
                }
                syn::Item::Trait(t) => {
                    for ti in &t.items {
                        if let syn::TraitItem::Fn(m) = ti {
                            if let Some(b) = &m.default {
                                self.add(&m.sig.ident.to_string(), b.to_token_stream());
                            }
                        }
                    }
                }
                syn::Item::Static(s) => {
                    self.statics.insert(s.ident.to_string(), (!matches!(s.mutability, syn::StaticMutability::None), toks(&s.ty)));
                }
                syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        self.walk(inner);
                    }
                }
                syn::Item::Macro(m) if m.mac.path.segments.last().map(|s| s.ident == "verus").unwrap_or(false) => {
                    if let Ok(inner) = verus_syn::parse2::<verus_syn::File>(m.mac.tokens.clone()) {
                        self.walk_verus(&inner.items);
                    }
                }
                _ => {}
            }
        }
    }
    fn walk_verus(&mut self, items: &[verus_syn::Item]) {
        for it in items {
            match it {
                verus_syn::Item::Fn(f) => self.add(&f.sig.ident.to_string(), f.block.to_token_stream()),
                verus_syn::Item::Impl(im) => {
                    for ii in &im.items {
                        if let verus_syn::ImplItem::Fn(m) = ii {
                            self.add(&m.sig.ident.to_string(), m.block.to_token_stream());
                        }
                    }
                }
                verus_syn::Item::Static(s) => {
                    self.statics.insert(s.ident.to_string(), (!matches!(s.mutability, verus_syn::StaticMutability::None), toks(&s.ty)));
                }
                verus_syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        self.walk_verus(inner);
                    }
                }
                _ => {}
            }
        }
    }
    fn add(&mut self, name: &str, body: TokenStream) {
        self.bodies.entry(name.to_string()).or_default().push(body);
    }

    /// Why `name`'s result may depend on more than its arguments (empty = pure as far as we can
    /// tell). `body` is the box's own body.
    pub fn purity_problems(&self, label: &str, body: &TokenStream, float_inputs: bool) -> Vec<String> {
        let mut out = BTreeSet::new();
        let nan_bits = if float_inputs { NAN_BITS } else { &[] };
        let mut seen = BTreeSet::new();
        let mut work = vec![(label.to_string(), body.clone())];
        while let Some((who, b)) = work.pop() {
            let mut calls = vec![];
            self.scan(&who, b, nan_bits, &mut calls, &mut out);
            for c in calls {
                if seen.insert(c.clone()) {
                    for cb in self.bodies.get(&c).into_iter().flatten() {
                        work.push((c.clone(), cb.clone()));
                    }
                }
            }
        }
        out.into_iter().map(|p| format!("`{label}` is not a pure function, so it cannot be a deterministic black box: {p}")).collect()
    }

    fn scan(&self, who: &str, ts: TokenStream, nan_bits: &[&str], calls: &mut Vec<String>, out: &mut BTreeSet<String>) {
        let tt: Vec<TokenTree> = ts.into_iter().collect();
        for (i, t) in tt.iter().enumerate() {
            match t {
                TokenTree::Group(g) => self.scan(who, g.stream(), nan_bits, calls, out),
                TokenTree::Ident(id) => {
                    let s = id.to_string();
                    if IMPURE.contains(&s.as_str()) || s.starts_with("Atomic") {
                        out.insert(format!("`{s}` in `{who}`"));
                    }
                    if nan_bits.contains(&s.as_str()) {
                        out.insert(format!("`{s}` in `{who}` can tell NaNs apart (a box's float inputs count all NaNs as equal)"));
                    }
                    if s == "mut" && i > 0 && matches!(&tt[i - 1], TokenTree::Punct(p) if p.as_char() == '&') {
                        out.insert(format!("`&mut` in `{who}`"));
                    }
                    if (s == "std" || s == "core" || s == "alloc") && i + 3 < tt.len() {
                        if let TokenTree::Ident(m) = &tt[i + 3] {
                            if STD_IMPURE_MODS.contains(&m.to_string().as_str()) {
                                out.insert(format!("`{s}::{m}` in `{who}`"));
                            }
                        }
                    }
                    if let Some((m, ty)) = self.statics.get(&s) {
                        let ty_n = ty.replace(' ', "");
                        if *m {
                            out.insert(format!("reads `static mut {s}` in `{who}`"));
                        } else if IMPURE.iter().any(|w| ty_n.contains(w)) || ty_n.contains("Atomic") {
                            out.insert(format!("reads interior-mutable static `{s}` in `{who}`"));
                        }
                    }
                    let next_is_call = matches!(tt.get(i + 1), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
                        || (matches!(tt.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == ':')
                            && matches!(tt.get(i + 3), Some(TokenTree::Punct(p)) if p.as_char() == '<'));
                    if next_is_call && self.bodies.contains_key(&s) {
                        calls.push(s);
                    }
                }
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fns(src: &str) -> Vec<verus_syn::ItemFn> {
        let f: verus_syn::File = verus_syn::parse_str(src).unwrap();
        f.items.into_iter().filter_map(|i| if let verus_syn::Item::Fn(f) = i { Some(f) } else { None }).collect()
    }

    fn index(src: &str) -> CrateIndex {
        let mut ix = CrateIndex::default();
        ix.walk(&syn::parse_file(src).unwrap().items);
        ix
    }

    #[test]
    fn shape() {
        let v = fns("pub uninterp spec fn vopt_box_lg(x: f64) -> f64;
            #[verifier::external_body] pub fn lg(x: f64) -> (r: f64) ensures canon(r) == canon(vopt_box_lg(canon(x))) { x }
            #[verifier::external_body] pub fn lh(x: f64) -> (r: f64) ensures r == 0.0 { x }
            #[verifier::external_body] pub fn lk(x: &mut f64) -> (r: f64) ensures r == vopt_box_lk(x) { *x }");
        let decls: BTreeMap<String, verus_syn::ItemFn> = v.iter().filter(|f| f.sig.ident.to_string().starts_with(PREFIX)).map(|f| (f.sig.ident.to_string(), f.clone())).collect();
        assert!(decl_problems(&decls).is_empty(), "{:?}", decl_problems(&decls));
        assert!(shape_problems(&v[1], &None, "lg", &decls).is_empty());
        assert!(!shape_problems(&v[2], &None, "lh", &decls).is_empty());
        assert!(!shape_problems(&v[3], &None, "lk", &decls).is_empty());
        let bad = fns("pub open spec fn vopt_box_lg(x: f64) -> f64 { 0.0 }");
        let d2: BTreeMap<String, verus_syn::ItemFn> = bad.iter().map(|f| (f.sig.ident.to_string(), f.clone())).collect();
        assert!(!decl_problems(&d2).is_empty());
    }

    #[test]
    fn paths() {
        let n = |s: &str| strip_paths(s, &["canon(", PREFIX]);
        assert_eq!(n("crate::vopt_ieee64::canon(r)==crate::a::b::vopt_box_f(x)"), "canon(r)==vopt_box_f(x)");
        assert_eq!(n("a::c(x)"), "a::c(x)");
    }

    #[test]
    fn purity() {
        let ix = index("
            const T: [(f64, f64); 1] = [(0.5, 1.5)];
            static S: f64 = 1.0;
            static C: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            fn helper(x: f64) -> f64 { x.ln() * S }
            fn bad_helper(x: f64) -> f64 { C.load(std::sync::atomic::Ordering::Relaxed) as f64 + x }
            fn lg(x: f64) -> f64 { T.iter().fold(0.0, |s, t| s + t.1 / (x + t.0)) + helper(x) }
            fn lb(x: f64) -> f64 { bad_helper(x) }
        ");
        let body = |n: &str| ix.bodies[n][0].clone();
        assert!(ix.purity_problems("lg", &body("lg"), true).is_empty(), "{:?}", ix.purity_problems("lg", &body("lg"), true));
        assert!(!ix.purity_problems("lb", &body("lb"), true).is_empty());
        let nb = index("fn nb(x: f64) -> f64 { if x.to_bits() == 0 { 1.0 } else { 0.0 } }");
        assert!(!nb.purity_problems("nb", &nb.bodies["nb"][0], true).is_empty());
        assert!(nb.purity_problems("nb", &nb.bodies["nb"][0], false).is_empty());
    }
}
