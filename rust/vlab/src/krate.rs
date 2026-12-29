//! Crate mode: checks that run on a scratch copy of a real crate.
//!
//! * `snapshot` / `diff`: rustc's expansion of the whole crate in a normal build (ghost code
//!   erased) is the executable code. Wrapping items in `verus!`, adding specs, proofs and
//!   spec/proof functions must leave it identical; only items named with an allowed prefix
//!   (the candidate and its helpers) may be added.
//! * `verify`: `cargo verus verify` on the package, with the settings that let cargo reuse the
//!   verified vstd between runs (pinned `VERUS_Z3_PATH`, identical command every time).
//! * `guard`: banned constructs in a candidate snippet (no assumptions, no external code).
//! * `erased`: the erased source of one function, for splicing the proved candidate back as
//!   plain Rust.
use crate::proc;
use proc_macro2::TokenStream;
use quote::ToTokens;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::Duration;
use syn::visit_mut::VisitMut;

// ------------------------------------------------------------------ expansion

/// rustc's expansion of the package's library (a normal build: ghost code is erased).
pub fn expand(dir: &Path, pkg: &str, timeout: Duration) -> Result<syn::File, String> {
    let o = proc::run_env(
        "cargo",
        &["rustc", "-p", pkg, "--lib", "-q", "--profile", "check", "--", "-Zunpretty=expanded"],
        dir,
        timeout,
        false,
        &[("RUSTC_BOOTSTRAP", "1")],
    );
    if o.timed_out {
        return Err(format!("expansion timed out after {} s", timeout.as_secs()));
    }
    if o.status != Some(0) {
        return Err(format!("expansion failed:\n{}", tail(&o.stderr, 6000)));
    }
    let mut f = syn::parse_file(&o.stdout).map_err(|e| format!("could not parse rustc's expansion: {e}"))?;
    ghost_fold(&mut f);
    Ok(f)
}

// ------------------------------------------------------------------ ghost folding

/// Atomic wrapper methods (`x.vopt_load(o, Tracked(t))` in proof copies) and the plain call
/// they stand for (`x.load(o)`).
pub(crate) const ATOMIC_WRAPPERS: &[&str] = &[
    "load", "store", "swap", "compare_exchange", "compare_exchange_weak", "fetch_add", "fetch_sub", "fetch_and", "fetch_nand", "fetch_or",
    "fetch_xor", "fetch_max", "fetch_min",
];
pub(crate) const TRACED_SUFFIX: &str = "_vopt_traced";

/// Undo what the proof copies add for the atomic-trace model, so the erased code compares
/// equal to (and is spliced back as) the plain original:
/// * ghost parameters (`Tracked<..>` / `Ghost<..>`) and the placeholders erasure leaves for
///   ghost arguments (`Tracked::assume_new_fallback(..)`) are dropped; they carry no runtime data;
/// * `x.vopt_load(o)` -> `x.load(o)` (the trusted wrappers just call the plain operation);
/// * a shim `fn f(args) { f_vopt_traced(args) }` takes the body of `f_vopt_traced` (inlining),
///   and remaining calls of `f_vopt_traced` become calls of `f`.
pub(crate) fn ghost_fold(f: &mut syn::File) {
    StripGhost.visit_file_mut(f);
    fold_shims(&mut f.items);
    RenameTraced.visit_file_mut(f);
}

fn is_ghost_type(t: &syn::Type) -> bool {
    matches!(t, syn::Type::Path(tp) if tp.path.segments.last().map(|s| s.ident == "Tracked" || s.ident == "Ghost").unwrap_or(false))
}

fn is_ghost_placeholder(e: &syn::Expr) -> bool {
    if let syn::Expr::Call(c) = e {
        if let syn::Expr::Path(p) = &*c.func {
            let segs: Vec<String> = p.path.segments.iter().map(|s| s.ident.to_string()).collect();
            let n = segs.len();
            return n >= 2 && (segs[n - 2] == "Tracked" || segs[n - 2] == "Ghost") && segs[n - 1].starts_with("assume_new");
        }
    }
    false
}

struct StripGhost;
impl VisitMut for StripGhost {
    fn visit_signature_mut(&mut self, sig: &mut syn::Signature) {
        let kept: syn::punctuated::Punctuated<syn::FnArg, syn::Token![,]> =
            sig.inputs.iter().filter(|a| !matches!(a, syn::FnArg::Typed(pt) if is_ghost_type(&pt.ty))).cloned().collect();
        sig.inputs = kept;
        syn::visit_mut::visit_signature_mut(self, sig);
    }
    fn visit_expr_call_mut(&mut self, c: &mut syn::ExprCall) {
        c.args = c.args.iter().filter(|a| !is_ghost_placeholder(a)).cloned().collect();
        syn::visit_mut::visit_expr_call_mut(self, c);
    }
    fn visit_expr_mut(&mut self, e: &mut syn::Expr) {
        // `vopt_fneg(x)` (any path) -> `-x`: Verus cannot verify unary minus on floats
        if let syn::Expr::Call(c) = e {
            if let syn::Expr::Path(p) = &*c.func {
                if p.path.segments.last().map(|s| (s.ident == "vopt_fneg" || s.ident == "vopt_fneg32")).unwrap_or(false) && c.args.len() == 1 {
                    let arg = c.args[0].clone();
                    let simple = matches!(arg, syn::Expr::Path(_) | syn::Expr::Lit(_) | syn::Expr::Call(_) | syn::Expr::MethodCall(_) | syn::Expr::Field(_) | syn::Expr::Index(_) | syn::Expr::Paren(_));
                    let arg = if simple { arg } else { syn::Expr::Paren(syn::ExprParen { attrs: vec![], paren_token: Default::default(), expr: Box::new(arg) }) };
                    *e = syn::Expr::Unary(syn::ExprUnary { attrs: vec![], op: syn::UnOp::Neg(Default::default()), expr: Box::new(arg) });
                }
            }
        }
        syn::visit_mut::visit_expr_mut(self, e);
    }
    fn visit_expr_method_call_mut(&mut self, m: &mut syn::ExprMethodCall) {
        m.args = m.args.iter().filter(|a| !is_ghost_placeholder(a)).cloned().collect();
        let name = m.method.to_string();
        if let Some(op) = name.strip_prefix("vopt_") {
            if ATOMIC_WRAPPERS.contains(&op) {
                m.method = syn::Ident::new(op, m.method.span());
            }
        }
        syn::visit_mut::visit_expr_method_call_mut(self, m);
    }
}

struct RenameTraced;
impl VisitMut for RenameTraced {
    fn visit_ident_mut(&mut self, i: &mut syn::Ident) {
        let s = i.to_string();
        if let Some(base) = s.strip_suffix(TRACED_SUFFIX) {
            if !base.is_empty() {
                *i = syn::Ident::new(base, i.span());
            }
        }
    }
}

/// The parameter names of a signature, in order (`self` included).
fn param_names(sig: &syn::Signature) -> Option<Vec<String>> {
    sig.inputs
        .iter()
        .map(|a| match a {
            syn::FnArg::Receiver(_) => Some("self".to_string()),
            syn::FnArg::Typed(pt) => match &*pt.pat {
                syn::Pat::Ident(pi) => Some(pi.ident.to_string()),
                _ => None,
            },
        })
        .collect()
}

/// Is `block` exactly `{ <target>(params..) }` (as `f(..)`, `Self::f(..)` or `self.f(..)`)?
fn is_shim_body(block: &syn::Block, target: &str, params: &[String]) -> bool {
    let stmts: Vec<&syn::Stmt> = block.stmts.iter().filter(|s| !matches!(s, syn::Stmt::Expr(syn::Expr::Block(eb), _) if eb.block.stmts.is_empty())).collect();
    let [syn::Stmt::Expr(e, None)] = stmts.as_slice() else { return false };
    let arg_names = |args: &syn::punctuated::Punctuated<syn::Expr, syn::Token![,]>| -> Vec<String> { args.iter().map(|a| a.to_token_stream().to_string()).collect() };
    match e {
        syn::Expr::Call(c) => {
            let syn::Expr::Path(p) = &*c.func else { return false };
            p.path.segments.last().map(|s| s.ident == target).unwrap_or(false) && arg_names(&c.args) == params
        }
        syn::Expr::MethodCall(m) => {
            let mut got = vec![m.receiver.to_token_stream().to_string()];
            got.extend(arg_names(&m.args));
            m.method == target && got == params
        }
        _ => false,
    }
}

fn fold_shims(items: &mut Vec<syn::Item>) {
    // free fns in this module
    let traced: BTreeMap<String, syn::ItemFn> = items
        .iter()
        .filter_map(|it| match it {
            syn::Item::Fn(f) if f.sig.ident.to_string().ends_with(TRACED_SUFFIX) => Some((f.sig.ident.to_string(), f.clone())),
            _ => None,
        })
        .collect();
    let mut folded: Vec<String> = vec![];
    for it in items.iter_mut() {
        if let syn::Item::Fn(f) = it {
            let t = format!("{}{TRACED_SUFFIX}", f.sig.ident);
            if let (Some(tf), Some(ps)) = (traced.get(&t), param_names(&f.sig)) {
                if param_names(&tf.sig).as_ref() == Some(&ps) && is_shim_body(&f.block, &t, &ps) {
                    f.block = tf.block.clone();
                    folded.push(t);
                }
            }
        }
    }
    items.retain(|it| !matches!(it, syn::Item::Fn(f) if folded.contains(&f.sig.ident.to_string())));
    for it in items.iter_mut() {
        match it {
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &mut m.content {
                    fold_shims(inner);
                }
            }
            syn::Item::Impl(im) => fold_impl(im),
            _ => {}
        }
    }
}

fn fold_impl(im: &mut syn::ItemImpl) {
    let traced: BTreeMap<String, syn::ImplItemFn> = im
        .items
        .iter()
        .filter_map(|ii| match ii {
            syn::ImplItem::Fn(f) if f.sig.ident.to_string().ends_with(TRACED_SUFFIX) => Some((f.sig.ident.to_string(), f.clone())),
            _ => None,
        })
        .collect();
    let mut folded: Vec<String> = vec![];
    for ii in im.items.iter_mut() {
        if let syn::ImplItem::Fn(f) = ii {
            let t = format!("{}{TRACED_SUFFIX}", f.sig.ident);
            if let (Some(tf), Some(ps)) = (traced.get(&t), param_names(&f.sig)) {
                if param_names(&tf.sig).as_ref() == Some(&ps) && is_shim_body(&f.block, &t, &ps) {
                    f.block = tf.block.clone();
                    folded.push(t);
                }
            }
        }
    }
    im.items.retain(|ii| !matches!(ii, syn::ImplItem::Fn(f) if folded.contains(&f.sig.ident.to_string())));
}

/// `vopt_deref_f64(e)` / `vopt_deref_f32(e)` as an operand of + - * / % (binary, unary minus or
/// compound assignment) is `e`: std defines float ops on a reference as the op on `*e`
/// (forward_ref macros). Lifts use the wrapper because vstd has no spec for the reference impls.
pub(crate) fn strip_float_deref(e: &mut syn::Expr) {
    use syn::{BinOp, Expr, UnOp};
    fn unwrap(op: &mut Expr) {
        if let Expr::Call(c) = op {
            if let Expr::Path(p) = &*c.func {
                let last = p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
                if (last == "vopt_deref_f64" || last == "vopt_deref_f32") && c.args.len() == 1 && p.qself.is_none() {
                    *op = c.args[0].clone();
                }
            }
        }
    }
    match e {
        Expr::Binary(b)
            if matches!(
                b.op,
                BinOp::Add(_) | BinOp::Sub(_) | BinOp::Mul(_) | BinOp::Div(_) | BinOp::Rem(_)
                    | BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_) | BinOp::DivAssign(_) | BinOp::RemAssign(_)
            ) =>
        {
            if !matches!(b.op, BinOp::AddAssign(_) | BinOp::SubAssign(_) | BinOp::MulAssign(_) | BinOp::DivAssign(_) | BinOp::RemAssign(_)) {
                unwrap(&mut b.left);
            }
            unwrap(&mut b.right);
        }
        Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => unwrap(&mut u.expr),
        _ => {}
    }
}

pub(crate) struct Normalize;
impl VisitMut for Normalize {
    fn visit_expr_mut(&mut self, e: &mut syn::Expr) {
        syn::visit_mut::visit_expr_mut(self, e);
        strip_float_deref(e);
    }
    fn visit_block_mut(&mut self, b: &mut syn::Block) {
        // Erased proof blocks and asserts leave empty blocks behind.
        b.stmts.retain(|s| {
            !matches!(s, syn::Stmt::Expr(syn::Expr::Block(eb), _) if eb.block.stmts.is_empty() && eb.label.is_none() && eb.attrs.is_empty())
        });
        syn::visit_mut::visit_block_mut(self, b);
    }
    fn visit_attributes_mut(&mut self, attrs: &mut Vec<syn::Attribute>) {
        // Doc comments and Verus' internal markers differ; neither changes what runs.
        // Everything else (inline, repr, cold, target_feature, ...) is kept and compared.
        attrs.retain(|a| {
            let p = a.path().to_token_stream().to_string().replace(' ', "");
            !(p == "doc" || p.starts_with("verus") || p.starts_with("verifier") || p == "allow" || p == "expect" || p == "warn")
        });
    }
    fn visit_item_mut(&mut self, i: &mut syn::Item) {
        syn::visit_mut::visit_item_mut(self, i);
        // `const X: T = { e };` (a proof block erased from the initializer) is `const X: T = e;`.
        let unwrap = |e: &mut Box<syn::Expr>| {
            if let syn::Expr::Block(b) = &**e {
                if b.attrs.is_empty() && b.label.is_none() && b.block.stmts.len() == 1 {
                    if let syn::Stmt::Expr(inner, None) = &b.block.stmts[0] {
                        *e = Box::new(inner.clone());
                    }
                }
            }
        };
        match i {
            syn::Item::Const(c) => unwrap(&mut c.expr),
            syn::Item::Static(c) => unwrap(&mut c.expr),
            _ => {}
        }
        // Verus requires spec/proof functions to be visible; exec visibility does not change behavior.
        match i {
            syn::Item::Fn(f) => f.vis = syn::Visibility::Inherited,
            syn::Item::Const(c) => c.vis = syn::Visibility::Inherited,
            syn::Item::Static(c) => c.vis = syn::Visibility::Inherited,
            _ => {}
        }
    }
    fn visit_impl_item_fn_mut(&mut self, f: &mut syn::ImplItemFn) {
        syn::visit_mut::visit_impl_item_fn_mut(self, f);
        f.vis = syn::Visibility::Inherited;
    }
}

/// Key for an item: its module path plus a kind and name. Impl blocks are split into their
/// items so a method can be compared on its own.
/// Items that only exist because of proof code and contain nothing executable after erasure:
/// `const _: () = ();` (from `broadcast use`) and `impl View`/`DeepView` blocks reduced to
/// associated types (their spec fns are erased).
fn ghost_residue(it: &syn::Item) -> bool {
    match it {
        syn::Item::Const(c) => c.ident == "_" && matches!(&*c.expr, syn::Expr::Tuple(t) if t.elems.is_empty()),
        syn::Item::Impl(im) => {
            let tr = im.trait_.as_ref().and_then(|(_, p, _)| p.segments.last()).map(|s| s.ident.to_string());
            matches!(tr.as_deref(), Some("View") | Some("DeepView")) && im.items.iter().all(|ii| matches!(ii, syn::ImplItem::Type(_)))
        }
        _ => false,
    }
}

fn collect(items: &[syn::Item], path: &str, out: &mut BTreeMap<String, String>) {
    for it in items {
        let mut it = it.clone();
        Normalize.visit_item_mut(&mut it);
        if ghost_residue(&it) {
            continue;
        }
        let key = |kind: &str, name: String| format!("{path}{kind} {name}");
        match &it {
            syn::Item::Use(_) | syn::Item::ExternCrate(_) => {}
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    collect(inner, &format!("{path}{}::", m.ident), out);
                } else {
                    out.insert(key("mod", m.ident.to_string()), String::new());
                }
            }
            syn::Item::Impl(im) => {
                let self_ty = im.self_ty.to_token_stream().to_string();
                let tr = im.trait_.as_ref().map(|(_, p, _)| p.to_token_stream().to_string());
                let generics = im.generics.to_token_stream().to_string();
                let head = match &tr {
                    Some(t) => format!("impl{generics} {t} for {self_ty}"),
                    None => format!("impl{generics} {self_ty}"),
                };
                // The impl header (where clauses, unsafe) is part of the behavior too.
                let mut hdr = im.clone();
                hdr.items.clear();
                // Splitting an inherent impl into several blocks (to wrap one method in verus!)
                // does not change behavior: an identical header is recorded once.
                let hk = format!("{path}{head} {{header}}");
                let hv = hdr.to_token_stream().to_string();
                if out.get(&hk) != Some(&hv) {
                    insert_unique(out, hk, hv);
                }
                for ii in &im.items {
                    let (k, n) = match ii {
                        syn::ImplItem::Fn(f) => ("fn", f.sig.ident.to_string()),
                        syn::ImplItem::Const(c) => ("const", c.ident.to_string()),
                        syn::ImplItem::Type(t) => ("type", t.ident.to_string()),
                        _ => ("item", ii.to_token_stream().to_string()),
                    };
                    insert_unique(out, format!("{path}{head} {k} {n}"), ii.to_token_stream().to_string());
                }
            }
            other => {
                let (kind, name) = match other {
                    syn::Item::Fn(f) => ("fn", f.sig.ident.to_string()),
                    syn::Item::Const(c) => ("const", c.ident.to_string()),
                    syn::Item::Static(s) => ("static", s.ident.to_string()),
                    syn::Item::Struct(s) => ("struct", s.ident.to_string()),
                    syn::Item::Enum(e) => ("enum", e.ident.to_string()),
                    syn::Item::Union(u) => ("union", u.ident.to_string()),
                    syn::Item::Type(t) => ("type", t.ident.to_string()),
                    syn::Item::Trait(t) => ("trait", t.ident.to_string()),
                    syn::Item::Macro(m) => ("macro", m.ident.as_ref().map(|i| i.to_string()).unwrap_or_else(|| m.mac.path.to_token_stream().to_string())),
                    _ => ("item", other.to_token_stream().to_string().chars().take(80).collect()),
                };
                insert_unique(out, key(kind, name), other.to_token_stream().to_string());
            }
        }
    }
}

fn insert_unique(out: &mut BTreeMap<String, String>, k: String, v: String) {
    let mut key = k.clone();
    let mut n = 1;
    while out.contains_key(&key) {
        n += 1;
        key = format!("{k} #{n}");
    }
    out.insert(key, v);
}

pub fn items_map(f: &syn::File) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    collect(&f.items, "", &mut out);
    out
}

pub fn snapshot(dir: &Path, pkg: &str, out: &Path, timeout: Duration) -> Value {
    match expand(dir, pkg, timeout) {
        Err(e) => json!({ "ok": false, "error": e }),
        Ok(f) => {
            let m = items_map(&f);
            // the original's inferred types, for diffs that only add closure annotations
            let typed = typed_fns(dir, pkg, timeout).ok();
            if let Some(t) = &typed {
                let _ = std::fs::write(typed_path(out), serde_json::to_string(t).unwrap_or_default());
            }
            match serde_json::to_string(&m).map_err(|e| e.to_string()).and_then(|s| std::fs::write(out, s).map_err(|e| e.to_string())) {
                Ok(()) => json!({ "ok": true, "items": m.len(), "typed": typed.is_some() }),
                Err(e) => json!({ "ok": false, "error": e }),
            }
        }
    }
}

// ------------------------------------------------------------------ closure annotations

/// Verus needs `|x: T| -> (r: U) ensures .. { .. }` to say what a closure returns. Erased, that
/// leaves type annotations the original did not write (`|x: T| -> U { .. }`). They are allowed
/// when they change nothing: the item is otherwise identical, AND rustc infers exactly the same
/// type for every expression in the function as in the original (compared on rustc's typed HIR
/// with closure headers removed). An annotation that changes inference (say a float literal
/// that defaulted to f64 now being f32) changes some expression's type and is rejected.
struct StripClosureAnnotations;
impl VisitMut for StripClosureAnnotations {
    fn visit_expr_closure_mut(&mut self, c: &mut syn::ExprClosure) {
        c.output = syn::ReturnType::Default;
        for p in c.inputs.iter_mut() {
            if let syn::Pat::Type(pt) = p {
                *p = (*pt.pat).clone();
            }
        }
        syn::visit_mut::visit_expr_closure_mut(self, c);
    }
}

/// The item text with closure annotations removed (None if it does not parse back).
fn strip_closure_annotations(text: &str) -> Option<String> {
    if let Ok(mut it) = syn::parse_str::<syn::Item>(text) {
        StripClosureAnnotations.visit_item_mut(&mut it);
        return Some(it.to_token_stream().to_string());
    }
    let mut it = syn::parse_str::<syn::ImplItem>(text).ok()?;
    StripClosureAnnotations.visit_impl_item_mut(&mut it);
    Some(it.to_token_stream().to_string())
}

fn typed_path(baseline: &Path) -> PathBuf {
    baseline.with_extension("typed.json")
}

/// Every fn of the library in rustc's typed HIR (each expression followed by `as <its type>`),
/// by name, in source order, normalized by `norm_typed`. Fns whose text cannot be normalized
/// are recorded as "" (never equal to a real body).
pub fn typed_fns(dir: &Path, pkg: &str, timeout: Duration) -> Result<BTreeMap<String, Vec<String>>, String> {
    let o = proc::run_env(
        "cargo",
        &["rustc", "-p", pkg, "--lib", "-q", "--profile", "check", "--", "-Zunpretty=hir,typed"],
        dir,
        timeout,
        false,
        &[("RUSTC_BOOTSTRAP", "1")],
    );
    if o.status != Some(0) {
        return Err(format!("typed HIR failed:\n{}", tail(&o.stderr, 3000)));
    }
    Ok(split_typed_fns(&o.stdout))
}

fn split_typed_fns(text: &str) -> BTreeMap<String, Vec<String>> {
    let lines: Vec<&str> = text.lines().collect();
    let indent = |l: &str| l.len() - l.trim_start().len();
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut i = 0;
    while i < lines.len() {
        let t = lines[i].trim_start();
        let name = fn_name(t);
        if let Some(name) = name {
            let ind = indent(lines[i]);
            let mut j = i + 1;
            while j < lines.len() {
                let l = lines[j];
                let lt = l.trim_start();
                if !lt.is_empty() && indent(l) <= ind && !lt.starts_with('}') && !lt.starts_with(')') && !lt.starts_with(']') {
                    break;
                }
                j += 1;
            }
            let body = lines[i..j].join("\n");
            out.entry(name).or_default().push(norm_typed(&body).unwrap_or_default());
            i = j;
        } else {
            i += 1;
        }
    }
    out
}

/// `fn name(` at the start of a (trimmed) line, after optional qualifiers.
fn fn_name(t: &str) -> Option<String> {
    let mut t = t;
    for q in ["pub(crate) ", "pub(super) ", "pub ", "default ", "const ", "async ", "unsafe ", "extern \"C\" ", "extern \"Rust\" "] {
        if let Some(r) = t.strip_prefix(q) {
            t = r;
        }
    }
    let r = t.strip_prefix("fn ")?;
    let n: String = r.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
    let rest = &r[n.len()..];
    (!n.is_empty() && (rest.starts_with('(') || rest.starts_with('<'))).then_some(n)
}

/// Collapse whitespace, drop source spans (`{closure@src/lib.rs:3:4: 3:9}` -> `{closure}`) and
/// remove closure headers: parameter type ascriptions and `-> T`. Closures are found by their
/// typed wrapper `(<closure> as {closure@..})`. None when a header does not parse.
fn norm_typed(body: &str) -> Option<String> {
    let mut s: String = body.split_whitespace().collect::<Vec<_>>().join(" ");
    // erased proof blocks and asserts leave empty block statements (the untyped check drops them too)
    loop {
        let t = s.replace(" ({ } as ());", "").replace(" ({ } as ())", "");
        if t == s {
            break;
        }
        s = t;
    }
    // headers first (they are found through the spans)
    loop {
        let Some(m) = s.find(" as {closure@") else { break };
        // the matching `(` before the closure
        let b = s.as_bytes();
        let mut depth = 0i32;
        let mut k = m;
        let open = loop {
            if k == 0 {
                return None;
            }
            k -= 1;
            match b[k] {
                b')' | b']' | b'}' => depth += 1,
                b'(' | b'[' | b'{' => {
                    if depth == 0 {
                        break k;
                    }
                    depth -= 1;
                }
                _ => {}
            }
        };
        let end_span = m + s[m..].find('}')?;
        let clo = s[open + 1..m].trim_start().to_string();
        let (mv, clo) = match clo.strip_prefix("move ") {
            Some(r) => ("move ", r.to_string()),
            None => ("", clo),
        };
        let clo = clo.strip_prefix('|')?;
        let pe = clo.find('|')?;
        let params = strip_param_types(&clo[..pe])?;
        let mut rest = clo[pe + 1..].trim_start();
        if let Some(r) = rest.strip_prefix("->") {
            rest = skip_type(r.trim_start())?;
        }
        let new = format!("({mv}|{params}| {} as {{closure}}", rest.trim());
        s = format!("{}{}{}", &s[..open], new, &s[end_span + 1..]);
    }
    // remaining spans (in types such as `Map<Iter<f32>, {closure@..}>`)
    let mut out = String::new();
    let mut rest = s.as_str();
    while let Some(i) = rest.find("@") {
        let (a, b) = rest.split_at(i);
        if a.ends_with("{closure") || a.ends_with("{coroutine") || a.ends_with("{async block") || a.ends_with("{async closure") {
            out.push_str(a);
            let close = b.find('}')?;
            rest = &b[close..];
        } else {
            out.push_str(a);
            out.push('@');
            rest = &b[1..];
        }
    }
    out.push_str(rest);
    Some(out)
}

/// `a: T, &b: &U` -> `a, &b` (top-level `:` only; `::` in paths is kept).
fn strip_param_types(p: &str) -> Option<String> {
    let mut parts = vec![];
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in p.chars() {
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' | '>' => depth -= 1,
            _ => {}
        }
        if c == ',' && depth == 0 {
            parts.push(std::mem::take(&mut cur));
        } else {
            cur.push(c);
        }
    }
    if !cur.trim().is_empty() {
        parts.push(cur);
    }
    let mut out = vec![];
    for part in parts {
        let b = part.as_bytes();
        let mut depth = 0i32;
        let mut cut = part.len();
        for (i, &c) in b.iter().enumerate() {
            match c {
                b'(' | b'[' | b'{' | b'<' => depth += 1,
                b')' | b']' | b'}' | b'>' => depth -= 1,
                b':' if depth == 0 => {
                    let dbl = (i + 1 < b.len() && b[i + 1] == b':') || (i > 0 && b[i - 1] == b':');
                    if !dbl {
                        cut = i;
                        break;
                    }
                }
                _ => {}
            }
        }
        out.push(part[..cut].trim().to_string());
    }
    Some(out.join(", "))
}

/// Skip a type at the start of `s`; the closure body follows at the first top-level ` (` or ` {`.
fn skip_type(s: &str) -> Option<&str> {
    let b = s.as_bytes();
    let mut depth = 0i32;
    for i in 0..b.len() {
        match b[i] {
            b'(' | b'[' | b'<' => depth += 1,
            b')' | b']' | b'>' => depth -= 1,
            b' ' if depth == 0 && i + 1 < b.len() && (b[i + 1] == b'(' || b[i + 1] == b'{') => return Some(&s[i + 1..]),
            _ => {}
        }
        if depth < 0 {
            return None;
        }
    }
    None
}

/// Is `key` an added item the candidate may introduce? Its last path segment's name must
/// start with one of the prefixes (fns, consts, statics; or methods in an inherent impl).
fn allowed_addition(key: &str, prefixes: &[String]) -> bool {
    let name = key.rsplit(' ').next().unwrap_or("");
    let is_inherent = !key.contains(" for ");
    let kind_ok = key.contains("fn ") || key.contains("const ") || key.contains("static ");
    kind_ok && is_inherent && prefixes.iter().any(|p| !p.is_empty() && name.starts_with(p.as_str()))
}

pub fn diff(dir: &Path, pkg: &str, baseline: &Path, allow_prefix: &[String], timeout: Duration) -> Value {
    let base: BTreeMap<String, String> = match std::fs::read_to_string(baseline).map_err(|e| e.to_string()).and_then(|s| serde_json::from_str(&s).map_err(|e| e.to_string())) {
        Ok(b) => b,
        Err(e) => return json!({ "ok": false, "error": format!("baseline: {e}") }),
    };
    let now = match expand(dir, pkg, timeout) {
        Ok(f) => items_map(&f),
        Err(e) => return json!({ "ok": false, "error": e, "diffs": [] }),
    };
    let mut diffs = vec![];
    let mut added = vec![];
    // items that differ only by closure annotations: allowed if rustc infers the same types
    let annot_only: Vec<&String> = base
        .iter()
        .filter(|(k, v)| matches!(now.get(*k), Some(n) if n != *v && strip_closure_annotations(n).is_some() && strip_closure_annotations(n) == strip_closure_annotations(v)))
        .map(|(k, _)| k)
        .collect();
    let mut typed_ok: Vec<&String> = vec![];
    let mut typed_why: BTreeMap<&String, String> = BTreeMap::new();
    if !annot_only.is_empty() {
        let base_typed: Option<BTreeMap<String, Vec<String>>> =
            std::fs::read_to_string(typed_path(baseline)).ok().and_then(|s| serde_json::from_str(&s).ok());
        let now_typed = typed_fns(dir, pkg, timeout);
        for k in &annot_only {
            let name = k.rsplit(' ').next().unwrap_or("").to_string();
            let why = match (&base_typed, &now_typed) {
                (None, _) => Some("the baseline has no typed snapshot of the original, so closure annotations cannot be checked".to_string()),
                (_, Err(e)) => Some(e.clone()),
                (Some(b), Ok(n)) => {
                    let (bv, nv) = (b.get(&name), n.get(&name));
                    if bv.is_some() && bv == nv && bv.map(|v| v.iter().all(|x| !x.is_empty())).unwrap_or(false) {
                        None
                    } else {
                        Some("the added closure annotations change a type rustc infers (or could not be compared); write exactly the types the original infers".to_string())
                    }
                }
            };
            match why {
                None => typed_ok.push(k),
                Some(w) => {
                    typed_why.insert(k, w);
                }
            }
        }
    }
    for (k, v) in &base {
        match now.get(k) {
            None => diffs.push(json!({ "item": k, "kind": "missing", "msg": format!("`{k}` is missing after erasing ghost code") })),
            Some(n) if n != v && typed_ok.contains(&k) => {}
            Some(n) if n != v && typed_why.contains_key(k) => diffs.push(json!({
                "item": k,
                "kind": "changed",
                "msg": format!("`{k}`: only closure annotations were added, but {}.\n  before: {}\n  after:  {}", typed_why[k], clip(v, 700), clip(n, 700)),
            })),
            Some(n) if n != v => diffs.push(json!({
                "item": k,
                "kind": "changed",
                "msg": format!("`{k}`: the executable code changed (only specs and proofs may be added).\n  before: {}\n  after:  {}", clip(v, 700), clip(n, 700)),
            })),
            _ => {}
        }
    }
    for k in now.keys() {
        if !base.contains_key(k) {
            if allowed_addition(k, allow_prefix) {
                added.push(k.clone());
            } else {
                diffs.push(json!({ "item": k, "kind": "added", "msg": format!("`{k}` is new executable code (only spec/proof items, or items named with an allowed prefix, may be added)") }));
            }
        }
    }
    json!({ "ok": diffs.is_empty(), "diffs": diffs, "added": added })
}

// ------------------------------------------------------------------ erased source of one fn

/// Find a function in the expansion by `module::path::name` (free fn) or `Type::name` (method)
/// and return its erased source, pretty-printed.
pub fn erased(dir: &Path, pkg: &str, names: &[String], timeout: Duration) -> Value {
    let f = match expand(dir, pkg, timeout) {
        Ok(f) => f,
        Err(e) => return json!({ "ok": false, "error": e }),
    };
    let mut found: BTreeMap<String, String> = BTreeMap::new();
    find_fns(&f.items, "", names, &mut found);
    let missing: Vec<&String> = names.iter().filter(|n| !found.contains_key(*n)).collect();
    json!({ "ok": missing.is_empty(), "fns": found, "missing": missing })
}

fn unparse_fn(f: syn::ItemFn) -> String {
    let mut f = f;
    Normalize.visit_item_fn_mut(&mut f);
    prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items: vec![syn::Item::Fn(f)] })
}

fn find_fns(items: &[syn::Item], path: &str, names: &[String], out: &mut BTreeMap<String, String>) {
    for it in items {
        match it {
            syn::Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    find_fns(inner, &format!("{path}{}::", m.ident), names, out);
                }
            }
            syn::Item::Fn(f) => {
                let full = format!("{path}{}", f.sig.ident);
                for n in names {
                    if *n == full || (!n.contains("::") && *n == f.sig.ident.to_string()) {
                        out.insert(n.clone(), unparse_fn(f.clone()));
                    }
                }
            }
            // helper consts/statics a candidate added (e.g. a lookup table)
            syn::Item::Const(_) | syn::Item::Static(_) => {
                let ident = match it {
                    syn::Item::Const(c) => c.ident.to_string(),
                    syn::Item::Static(c) => c.ident.to_string(),
                    _ => unreachable!(),
                };
                let full = format!("{path}{ident}");
                for n in names {
                    if *n == full || (!n.contains("::") && *n == ident) {
                        let mut item = it.clone();
                        Normalize.visit_item_mut(&mut item);
                        out.insert(n.clone(), prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items: vec![item] }));
                    }
                }
            }
            syn::Item::Impl(im) if im.trait_.is_none() => {
                let ty = im.self_ty.to_token_stream().to_string().replace(' ', "");
                let ty_base = ty.split('<').next().unwrap_or(&ty).to_string();
                for ii in &im.items {
                    if let syn::ImplItem::Fn(m) = ii {
                        let full = format!("{path}{ty_base}::{}", m.sig.ident);
                        let short = format!("{ty_base}::{}", m.sig.ident);
                        for n in names {
                            if *n == full || *n == short {
                                let as_fn = syn::ItemFn { attrs: m.attrs.clone(), vis: m.vis.clone(), sig: m.sig.clone(), block: Box::new(m.block.clone()) };
                                out.insert(n.clone(), unparse_fn(as_fn));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

// ------------------------------------------------------------------ verify

pub fn verus_dir() -> PathBuf {
    crate::verus::verus_bin().parent().map(|p| p.to_path_buf()).unwrap_or_default()
}

/// `cargo verus verify -p PKG` with the settings that keep vstd cached across runs:
/// VERUS_Z3_PATH pinned to the value the verus driver itself sets, and the exact same
/// command line every time (extra verus flags change cargo's fingerprint of vstd).
pub fn verify(dir: &Path, pkg: &str, timeout: Duration) -> Value {
    let vd = verus_dir();
    let cargo_verus = vd.join("cargo-verus");
    let z3 = format!("{}/./z3", vd.display());
    let path = format!("{}:{}", vd.display(), std::env::var("PATH").unwrap_or_default());
    let o = proc::run_env(
        cargo_verus.to_str().unwrap_or("cargo-verus"),
        &["verus", "verify", "-p", pkg, "--", "--expand-errors"],
        dir,
        timeout,
        true,
        &[("VERUS_Z3_PATH", z3.as_str()), ("PATH", path.as_str())],
    );
    let all = format!("{}\n{}", o.stdout, o.stderr);
    // The last "verification results" line belongs to the package (vstd's comes first when
    // it is rebuilt).
    let mut verified = 0u64;
    let mut errors = 0u64;
    let mut saw_results = false;
    let mut rebuilt_vstd = false;
    for l in all.lines() {
        if let Some(rest) = l.strip_prefix("verification results:: ") {
            if saw_results {
                rebuilt_vstd = true;
            }
            saw_results = true;
            let nums: Vec<u64> = rest.split(|c: char| !c.is_ascii_digit()).filter_map(|x| x.parse().ok()).collect();
            if nums.len() >= 2 {
                verified = nums[0];
                errors = nums[1];
            }
        }
    }
    let messages = parse_messages(&all);
    let verdict = if o.timed_out {
        "timeout"
    } else if o.status == Some(0) && errors == 0 {
        "proved"
    } else if saw_results && errors > 0 {
        "failed"
    } else {
        "error"
    };
    json!({
        "prover": "verus",
        "module": pkg,
        "verdict": verdict,
        "verified": verified,
        "errors": errors,
        "failedFns": messages.iter().filter_map(|m| m["fn"].as_str().map(String::from)).collect::<std::collections::BTreeSet<_>>(),
        "messages": messages,
        "wallMs": o.ms as u64,
        "peakRssMb": o.peak_rss_mb,
        "outOfMemory": o.mem_killed.is_some(),
        "rebuiltVstd": rebuilt_vstd,
        // cargo reused an earlier successful verification of unchanged sources
        "cached": !saw_results && o.status == Some(0),
        "raw": tail(&all, 6000),
    })
}

/// Error and warning blocks with their file and line (rustc/Verus diagnostic format).
fn parse_messages(text: &str) -> Vec<Value> {
    let mut out = vec![];
    let mut cur: Vec<&str> = vec![];
    let flush = |cur: &mut Vec<&str>, out: &mut Vec<Value>| {
        if cur.is_empty() {
            return;
        }
        let t = cur.join("\n");
        let mut file = None;
        let mut line = None;
        for l in cur.iter() {
            if let Some(rest) = l.trim_start().strip_prefix("--> ") {
                let mut parts = rest.rsplitn(3, ':');
                let _col = parts.next();
                line = parts.next().and_then(|x| x.parse::<usize>().ok());
                file = parts.next().map(String::from);
                break;
            }
        }
        out.push(json!({ "text": clip(&t, 2500), "file": file, "line": line, "fn": Value::Null }));
        cur.clear();
    };
    for l in text.lines() {
        if l.starts_with("error") || l.starts_with("warning") || l.starts_with("verification results") || l.trim_start().starts_with("Compiling") || l.trim_start().starts_with("Checking") || l.trim_start().starts_with("Finished") {
            flush(&mut cur, &mut out);
            if l.starts_with("error") && !l.starts_with("error: aborting") && !l.starts_with("error: could not compile") {
                cur.push(l);
            }
        } else if !cur.is_empty() {
            cur.push(l);
        }
    }
    flush(&mut cur, &mut out);
    out.truncate(15);
    out
}

// ------------------------------------------------------------------ guard

/// Banned constructs in a candidate snippet (Verus source). `allow_unsafe`: the original
/// function itself uses unsafe.
pub fn guard(src: &str, allow_unsafe: bool) -> Value {
    let ts: TokenStream = match src.parse() {
        Ok(t) => t,
        Err(e) => return json!({ "ok": false, "violations": [{ "rule": "parse", "line": 1, "msg": format!("not valid Rust tokens: {e}") }] }),
    };
    let v = crate::verus::banned_violations(ts, allow_unsafe);
    json!({ "ok": v.is_empty(), "violations": v })
}

fn tail(s: &str, n: usize) -> String {
    if s.len() <= n {
        return s.to_string();
    }
    let mut i = s.len() - n;
    while !s.is_char_boundary(i) {
        i += 1;
    }
    format!("…{}", &s[i..])
}

fn clip(s: &str, n: usize) -> String {
    if s.len() <= n {
        return s.to_string();
    }
    let mut i = n;
    while !s.is_char_boundary(i) {
        i -= 1;
    }
    format!("{}…", &s[..i])
}

// ------------------------------------------------------------------ splice

/// Byte offset of a (1-based line, 0-based char column) position.
fn offset(src: &str, lc: proc_macro2::LineColumn) -> usize {
    let mut off = 0;
    for (i, l) in src.split_inclusive('\n').enumerate() {
        if i + 1 == lc.line {
            return off + l.char_indices().nth(lc.column).map(|(b, _)| b).unwrap_or(l.len());
        }
        off += l.len();
    }
    src.len()
}

pub(crate) fn span_range(src: &str, s: proc_macro2::Span) -> (usize, usize) {
    (offset(src, s.start()), offset(src, s.end()))
}

/// Locate `name` (free fn, `Type::method`, or `mod::path::fn`) in a file: (block range, whole item range).
fn locate(src: &str, f: &syn::File, name: &str) -> Option<((usize, usize), (usize, usize))> {
    use syn::spanned::Spanned;
    fn walk(src: &str, items: &[syn::Item], path: &str, name: &str) -> Option<((usize, usize), (usize, usize))> {
        for it in items {
            match it {
                syn::Item::Fn(fun) => {
                    let full = format!("{path}{}", fun.sig.ident);
                    if full == name || fun.sig.ident == name {
                        return Some((span_range(src, fun.block.span()), span_range(src, it.span())));
                    }
                }
                syn::Item::Impl(im) if im.trait_.is_none() => {
                    let ty = im.self_ty.to_token_stream().to_string().replace(' ', "");
                    let ty = ty.split('<').next().unwrap_or(&ty).to_string();
                    for ii in &im.items {
                        if let syn::ImplItem::Fn(m) = ii {
                            if format!("{ty}::{}", m.sig.ident) == name || format!("{path}{ty}::{}", m.sig.ident) == name {
                                return Some((span_range(src, m.block.span()), span_range(src, ii.span())));
                            }
                        }
                    }
                }
                syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        if let Some(r) = walk(src, inner, &format!("{path}{}::", m.ident), name) {
                            return Some(r);
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }
    walk(src, &f.items, "", name)
}

/// Replace the body of `name` in `file` with the body of the fn in `body_src` (plain Rust),
/// and insert `extra` (helper items) right after the function. Everything else is untouched.
pub fn splice(file: &Path, name: &str, body_src: &str, extra: Option<&str>, out: &Path) -> Value {
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => return json!({ "ok": false, "error": format!("{}: {e}", file.display()) }),
    };
    let f = match syn::parse_file(&src) {
        Ok(f) => f,
        Err(e) => return json!({ "ok": false, "error": format!("parse {}: {e}", file.display()) }),
    };
    let body_fn: syn::ItemFn = match syn::parse_str(body_src) {
        Ok(b) => b,
        Err(e) => return json!({ "ok": false, "error": format!("candidate body is not a plain Rust fn: {e}") }),
    };
    let Some(((b0, b1), (_, i1))) = locate(&src, &f, name) else {
        return json!({ "ok": false, "error": format!("`{name}` not found in {}", file.display()) });
    };
    // Re-indent the new block to the original's indentation.
    let line_start = src[..b0].rfind('\n').map(|i| i + 1).unwrap_or(0);
    let indent: String = src[line_start..].chars().take_while(|c| *c == ' ' || *c == '\t').collect();
    let pretty = prettyplease::unparse(&syn::File {
        shebang: None,
        attrs: vec![],
        items: vec![syn::Item::Fn(syn::ItemFn { attrs: vec![], vis: syn::Visibility::Inherited, sig: body_fn.sig.clone(), block: body_fn.block.clone() })],
    });
    let block_txt = match pretty.find('{') {
        Some(i) => pretty[i..].trim_end().to_string(),
        None => return json!({ "ok": false, "error": "could not print the candidate body" }),
    };
    let block_txt = block_txt.lines().enumerate().map(|(k, l)| if k == 0 || l.is_empty() { l.to_string() } else { format!("{indent}{l}") }).collect::<Vec<_>>().join("\n");
    let mut new_src = String::with_capacity(src.len() + block_txt.len());
    new_src.push_str(&src[..b0]);
    new_src.push_str(&block_txt);
    new_src.push_str(&src[b1..i1]);
    if let Some(x) = extra.filter(|x| !x.trim().is_empty()) {
        let x = x.trim_end().lines().map(|l| if l.is_empty() { String::new() } else { format!("{indent}{l}") }).collect::<Vec<_>>().join("\n");
        new_src.push_str("\n\n");
        new_src.push_str(&x);
    }
    new_src.push_str(&src[i1..]);
    if let Err(e) = syn::parse_file(&new_src) {
        return json!({ "ok": false, "error": format!("spliced file does not parse: {e}") });
    }
    match std::fs::write(out, &new_src) {
        Ok(()) => json!({ "ok": true }),
        Err(e) => json!({ "ok": false, "error": e.to_string() }),
    }
}

// ------------------------------------------------------------------ specs inside verus! blocks

/// Every exec/spec/proof fn inside `verus!` blocks of a file: (`name` or `Type::name`, fn).
fn verus_fns(src: &str) -> Result<Vec<(String, verus_syn::ItemFn)>, String> {
    let f = syn::parse_file(src).map_err(|e| format!("parse error: {e}"))?;
    let mut out = vec![];
    fn from_verus(items: &[verus_syn::Item], out: &mut Vec<(String, verus_syn::ItemFn)>) {
        for it in items {
            match it {
                verus_syn::Item::Fn(f) => out.push((f.sig.ident.to_string(), f.clone())),
                verus_syn::Item::Impl(im) if im.trait_.is_none() => {
                    let ty = im.self_ty.to_token_stream().to_string().replace(' ', "");
                    let ty = ty.split('<').next().unwrap_or(&ty).to_string();
                    for ii in &im.items {
                        if let verus_syn::ImplItem::Fn(m) = ii {
                            let as_fn = verus_syn::ItemFn { attrs: m.attrs.clone(), vis: m.vis.clone(), sig: m.sig.clone(), block: Box::new(m.block.clone()), semi_token: m.semi_token };
                            out.push((format!("{ty}::{}", m.sig.ident), as_fn));
                        }
                    }
                }
                verus_syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        from_verus(inner, out);
                    }
                }
                _ => {}
            }
        }
    }
    fn walk(items: &[syn::Item], out: &mut Vec<(String, verus_syn::ItemFn)>) -> Result<(), String> {
        for it in items {
            match it {
                syn::Item::Macro(m) if m.mac.path.segments.last().map(|s| s.ident == "verus").unwrap_or(false) => {
                    let inner: verus_syn::File = verus_syn::parse2(m.mac.tokens.clone()).map_err(|e| format!("inside verus! (line {}): {e}", e.span().start().line))?;
                    from_verus(&inner.items, out);
                }
                syn::Item::Mod(m) => {
                    if let Some((_, inner)) = &m.content {
                        walk(inner, out)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    walk(&f.items, &mut out)?;
    Ok(out)
}

fn fn_mode_exec(f: &verus_syn::ItemFn) -> bool {
    !matches!(f.sig.mode, verus_syn::FnMode::Spec(_) | verus_syn::FnMode::SpecChecked(_) | verus_syn::FnMode::Proof(_) | verus_syn::FnMode::ProofAxiom(_))
}

/// Spec checks for crate mode on one file:
/// * the target is inside `verus!`, has no `requires` (callers outside Verus are not checked),
///   and its `ensures` pins every output (return value and `&mut` params/self);
/// * if a candidate is given: same signature (up to the name), identical requires/ensures;
/// * no banned constructs (assumptions, external code, Verus-only cfg) anywhere in the
///   file's `verus!` blocks.
pub fn spec(file: &Path, target: &str, candidate: Option<&str>, allow_requires: bool, pkg_dir: Option<&Path>) -> Value {
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => return json!({ "ok": false, "problems": [format!("{}: {e}", file.display())] }),
    };
    let fns = match verus_fns(&src) {
        Ok(f) => f,
        Err(e) => return json!({ "ok": false, "problems": [e] }),
    };
    let find = |n: &str| fns.iter().find(|(k, _)| k == n || k.rsplit("::").next() == Some(n) && !n.contains("::")).map(|x| x.1.clone());
    let mut problems: Vec<String> = vec![];
    // banned constructs in all verus! blocks, cfg included: Verus, the tests and the erasure
    // check all see only this machine's configuration, so a cfg'd branch for another target
    // (or feature set) would ship unverified and untested, and a candidate could silently drop it.
    if let Ok(f) = syn::parse_file(&src) {
        fn macros(items: &[syn::Item], out: &mut Vec<TokenStream>) {
            for it in items {
                match it {
                    syn::Item::Macro(m) if m.mac.path.segments.last().map(|s| s.ident == "verus").unwrap_or(false) => out.push(m.mac.tokens.clone()),
                    syn::Item::Mod(m) => {
                        if let Some((_, inner)) = &m.content {
                            macros(inner, out)
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut ms = vec![];
        macros(&f.items, &mut ms);
        for ts in ms {
            for v in crate::verus::banned_violations(ts, true) {
                let j = serde_json::to_value(&v).unwrap_or_default();
                let mut msg = j["msg"].as_str().unwrap_or("").to_string();
                if msg.starts_with("`cfg`") || msg.starts_with("`cfg_attr`") {
                    msg = "`cfg` inside verus!: the proof would only cover this machine's configuration (target arch, features); targets whose behavior depends on cfg are not supported".into();
                }
                problems.push(format!("line {}: {msg}", j["line"]));
            }
        }
    }
    let Some(t) = find(target) else {
        return json!({ "ok": false, "problems": [format!("`{target}` is not inside a `verus!` block in {}", file.display())] });
    };
    if !fn_mode_exec(&t) {
        problems.push(format!("`{target}` must stay an exec fn"));
    }
    let ts = crate::verus::entry_spec(&t);
    if !ts.requires.is_empty() && !allow_requires {
        problems.push(format!("`{target}` must not have `requires`: its callers are outside Verus, so a precondition would be an unchecked assumption (got {:?})", ts.requires));
    }
    match crate::verus::outputs(&t) {
        Err(e) => problems.push(format!("`{target}`: {e}")),
        Ok(outs) => {
            if outs.is_empty() {
                problems.push(format!("`{target}` has no outputs to pin (no return value and no `&mut` parameter)"));
            }
            for o in &outs {
                if !ts.ensures.iter().any(|c| crate::verus::pins(c, o, &outs)) {
                    problems.push(format!(
                        "`{target}`: no ensures clause pins output `{o}` (need `{o} == <expression of the inputs>`, with `old(..)` for initial values of `&mut` parameters)"
                    ));
                }
            }
        }
    }
    for a in &t.attrs {
        let p = a.to_token_stream().to_string();
        if p.contains("external") || p.contains("assume") {
            problems.push(format!("`{target}`: attribute `{p}` is not allowed"));
        }
    }
    if let Some(d) = pkg_dir {
        let owner = target.rsplit_once("::").map(|(o, _)| o.rsplit("::").next().unwrap_or(o).to_string());
        problems.extend(crate::region::view_problems_for(d, &t, &owner, target));
    }
    let mut cand_spec = Value::Null;
    if let Some(c) = candidate {
        match find(c) {
            None => problems.push(format!("candidate `{c}` is not inside a `verus!` block")),
            Some(cf) => {
                let cs = crate::verus::entry_spec(&cf);
                let rename = |s: &str, from: &str| s.replacen(&format!("fn {from}"), "fn _", 1);
                let tn = target.rsplit("::").next().unwrap_or(target);
                let cn = c.rsplit("::").next().unwrap_or(c);
                if rename(&cs.sig, cn) != rename(&ts.sig, tn) {
                    problems.push(format!("candidate signature must match `{}` (got `{}`)", ts.sig, cs.sig));
                }
                if cs.requires != ts.requires || cs.ensures != ts.ensures {
                    problems.push(format!("candidate must have exactly the target's requires/ensures:\n  requires: {:?}\n  ensures:  {:?}", ts.requires, ts.ensures));
                }
                if !fn_mode_exec(&cf) {
                    problems.push("candidate must be an exec fn".into());
                }
                cand_spec = json!(cs);
            }
        }
    }
    json!({ "ok": problems.is_empty(), "problems": problems, "target": ts, "candidate": cand_spec, "conditional": !ts.requires.is_empty() })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closure_annotations_stripped() {
        let a = strip_closure_annotations("fn f(s: &[f32]) -> f32 { s.iter().map(|&v: &f32| -> f32 { v * v }).sum::<f32>() }").unwrap();
        let b = strip_closure_annotations("fn f(s: &[f32]) -> f32 { s.iter().map(|&v| { v * v }).sum::<f32>() }").unwrap();
        assert_eq!(a, b);
        // a real change is still a change
        let c = strip_closure_annotations("fn f(s: &[f32]) -> f32 { s.iter().map(|&v| { v + v }).sum::<f32>() }").unwrap();
        assert_ne!(a, c);
    }

    #[test]
    fn typed_hir_normalized() {
        let orig = "fn f(s: &'_ [f32]) -> f32 ({ ((s as &[f32]).iter().map((|&v| ({ ((v as f32) * (v as f32) as f32) } as f32) as {closure@src/lib.rs:3:9: 3:14})) as Map<Iter<'_, f32>, {closure@src/lib.rs:3:9: 3:14}>).sum::<f32>() } as f32)";
        let ann = "fn f(s: &'_ [f32]) -> f32 ({ ((s as &[f32]).iter().map((|&v: &'_ f32| -> f32\n ({ ((v as f32) * (v as f32) as f32) } as f32) as {closure@src/lib.rs:3:9: 3:40})) as Map<Iter<'_, f32>, {closure@src/lib.rs:3:9: 3:40}>).sum::<f32>() } as f32)";
        assert_eq!(norm_typed(orig), norm_typed(ann));
        assert!(norm_typed(orig).unwrap().contains("{closure}"));
        // same code, a different inferred type
        let f64v = orig.replace("as f32) * (v as f32) as f32", "as f64) * (v as f64) as f64");
        assert_ne!(norm_typed(orig), norm_typed(&f64v));
        // tuple return types and `move`
        let t = "fn g() ({ let c = (move |a: u8, (b, c): (u8, u8)| -> (u8, u8) ((a as u8, b as u8) as (u8, u8)) as {closure@x.rs:1:1: 1:2}); } as ())";
        let u = "fn g() ({ let c = (move |a, (b, c)| ((a as u8, b as u8) as (u8, u8)) as {closure@x.rs:1:1: 1:9}); } as ())";
        assert_eq!(norm_typed(t), norm_typed(u));
        // erased proof blocks
        assert_eq!(norm_typed("fn h() ({ let a = (1 as u8); ({ } as ()) let b = (a as u8); ({ } as ()); } as ())"), norm_typed("fn h() ({ let a = (1 as u8); let b = (a as u8); } as ())"));
    }

    #[test]
    fn typed_fns_split() {
        let text = "mod m {\n    fn a(x: u8) -> u8 ({ (x as u8) } as u8)\n    fn b() ({\n        ()\n    } as ())\n}\nfn a() ({ } as ())\n";
        let m = split_typed_fns(text);
        assert_eq!(m["a"].len(), 2);
        assert_eq!(m["b"].len(), 1);
        assert!(m["b"][0].contains("()"));
    }
}
