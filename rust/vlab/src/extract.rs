//! `vlab extract`: copy a function out of a real crate into standalone code that Verus can take.
//!
//! The function may be generic (`T: num_traits::Float + ...`) and nested inside other functions
//! or methods. Extraction:
//!   1. finds the function by name (`rms_row`, or a suffix of its enclosing names such as
//!      `inner::rms_row` / `RmsNorm::cpu_fwd::inner::rms_row`), anywhere in the file;
//!   2. replaces the chosen generic parameters with concrete types (`T=f32`) and drops them;
//!   3. rewrites the `num_traits` calls that the concrete type resolves statically, with a fixed
//!      table (`x.as_()` -> `x` when T is the target, `T::zero()` -> `0.0f32`, `T::from_f32(e)` ->
//!      `Some(e)`, `Some(e).unwrap_or_else(..)` -> `e`, ...), recording every rewrite;
//!   4. adds the functions of the same file it calls (recursively), extracted the same way.
//!
//! Trusted (stated in every result): each rewrite is what the compiler's monomorphization does
//! for that type with num_traits' implementations (for f32/f64 they forward to the inherent
//! methods of the same name). Everything else is copied token for token.
//!
//! Running extraction on the PATCHED real source and comparing with the proved code
//! (`vopt extract-check`) checks that the proved code is exactly the patch's instance.
use proc_macro2::TokenStream;
use quote::{quote, ToTokens};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use syn::visit::Visit;
use syn::visit_mut::VisitMut;
use syn::{Expr, ExprCall, ExprMethodCall, ExprPath, GenericParam, ItemFn, Type};

/// A function found in the file, with the names of the items enclosing it.
struct Found {
    path: Vec<String>,
    item: ItemFn,
}

#[derive(Default)]
struct Collect {
    stack: Vec<String>,
    found: Vec<Found>,
}

impl<'a> Visit<'a> for Collect {
    fn visit_item_fn(&mut self, f: &'a ItemFn) {
        let mut path = self.stack.clone();
        path.push(f.sig.ident.to_string());
        self.found.push(Found { path, item: f.clone() });
        self.stack.push(f.sig.ident.to_string());
        syn::visit::visit_item_fn(self, f);
        self.stack.pop();
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.stack.push(f.sig.ident.to_string());
        syn::visit::visit_impl_item_fn(self, f);
        self.stack.pop();
    }
    fn visit_item_impl(&mut self, i: &'a syn::ItemImpl) {
        let name = match &*i.self_ty {
            Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default(),
            _ => String::new(),
        };
        self.stack.push(name);
        syn::visit::visit_item_impl(self, i);
        self.stack.pop();
    }
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        self.stack.push(m.ident.to_string());
        syn::visit::visit_item_mod(self, m);
        self.stack.pop();
    }
}

fn find<'a>(all: &'a [Found], name: &str) -> Result<&'a Found, String> {
    let want: Vec<&str> = name.split("::").collect();
    let hits: Vec<&Found> = all.iter().filter(|f| f.path.len() >= want.len() && f.path[f.path.len() - want.len()..].iter().zip(&want).all(|(a, b)| a == b)).collect();
    match hits.len() {
        1 => Ok(hits[0]),
        0 => Err(format!("no function `{name}` in the file")),
        _ => Err(format!("`{name}` is ambiguous: {}", hits.iter().map(|f| f.path.join("::")).collect::<Vec<_>>().join(", "))),
    }
}

fn is_float(t: &str) -> bool {
    t == "f32" || t == "f64"
}

/// Substitutes generic parameters and rewrites num_traits calls.
struct Spec<'a> {
    subst: &'a BTreeMap<String, String>,
    /// for `x.as_()`: the target of the parameter's single `AsPrimitive<..>` bound
    as_target: BTreeMap<String, String>,
    rewrites: Vec<String>,
    problems: Vec<String>,
}

impl Spec<'_> {
    fn ty(&self, p: &str) -> Option<&String> {
        self.subst.get(p)
    }
    /// `T::name` with T substituted: (concrete type, name)
    fn assoc(&self, e: &ExprPath) -> Option<(String, String)> {
        if e.qself.is_some() || e.path.segments.len() != 2 {
            return None;
        }
        let t = e.path.segments[0].ident.to_string();
        let c = self.ty(&t)?.clone();
        Some((c, e.path.segments[1].ident.to_string()))
    }
    fn note(&mut self, from: &dyn ToTokens, to: &dyn ToTokens) {
        self.rewrites.push(format!("{}  =>  {}", from.to_token_stream(), to.to_token_stream()));
    }
}

/// num_traits constants: `T::zero()` etc. for a float type
fn constant(c: &str, name: &str) -> Option<TokenStream> {
    if !is_float(c) {
        return None;
    }
    let t: TokenStream = c.parse().unwrap();
    let lit = |v: &str| -> TokenStream { format!("{v}{c}").parse().unwrap() };
    Some(match name {
        "zero" => lit("0.0"),
        "one" => lit("1.0"),
        "nan" => quote!(#t::NAN),
        "infinity" => quote!(#t::INFINITY),
        "neg_infinity" => quote!(#t::NEG_INFINITY),
        "neg_zero" => lit("-0.0"),
        "epsilon" => quote!(#t::EPSILON),
        "max_value" => quote!(#t::MAX),
        "min_value" => quote!(#t::MIN),
        "min_positive_value" => quote!(#t::MIN_POSITIVE),
        _ => return None,
    })
}

impl VisitMut for Spec<'_> {
    fn visit_type_mut(&mut self, t: &mut Type) {
        if let Type::Path(p) = t {
            if p.qself.is_none() && p.path.segments.len() == 1 && p.path.segments[0].arguments.is_empty() {
                if let Some(c) = self.ty(&p.path.segments[0].ident.to_string()) {
                    *t = syn::parse_str(c).unwrap();
                    return;
                }
            }
        }
        syn::visit_mut::visit_type_mut(self, t);
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        // children first, so rewrites compose (`T::from_f32(m).unwrap_or_else(T::nan)`); for a
        // call of `T::name` only the arguments (the path is rewritten with the call)
        match e {
            Expr::Call(c) if matches!(&*c.func, Expr::Path(p) if self.assoc(p).is_some()) => {
                for a in c.args.iter_mut() {
                    self.visit_expr_mut(a);
                }
            }
            _ => syn::visit_mut::visit_expr_mut(self, e),
        }
        let new: Option<Expr> = match &*e {
            // T::zero(), T::from_f32(x), ...
            Expr::Call(ExprCall { func, args, .. }) => match &**func {
                Expr::Path(p) => match self.assoc(p) {
                    Some((c, name)) if args.is_empty() => constant(&c, &name).map(|ts| syn::parse2(ts).unwrap()),
                    Some((c, name)) if args.len() == 1 && name.starts_with("from_") => {
                        let src = &name[5..];
                        if src == c && is_float(&c) {
                            let a = &args[0];
                            Some(syn::parse_quote!(Some(#a)))
                        } else {
                            self.problems.push(format!("no rewrite for `{}` with T = {c}", quote!(#e)));
                            None
                        }
                    }
                    Some((c, _)) => {
                        // T::method(args): the concrete type's own (inherent) function
                        let t: Type = syn::parse_str(&c).unwrap();
                        let name = &p.path.segments[1].ident;
                        Some(syn::parse_quote!(#t::#name(#args)))
                    }
                    None => None,
                },
                _ => None,
            },
            // T::nan as a function value
            Expr::Path(p) => match self.assoc(p) {
                Some((c, name)) => match constant(&c, &name) {
                    Some(ts) => Some(syn::parse_quote!((|| #ts))),
                    None => {
                        let t: Type = syn::parse_str(&c).unwrap();
                        let name = &p.path.segments[1].ident;
                        Some(syn::parse_quote!(#t::#name))
                    }
                },
                None => None,
            },
            Expr::MethodCall(ExprMethodCall { receiver, method, args, turbofish, .. }) => {
                let m = method.to_string();
                if m == "as_" && args.is_empty() && turbofish.is_none() {
                    // x.as_(): AsPrimitive's `self as Target`; Target is the bound's type
                    match self.as_target.values().next().cloned() {
                        Some(tgt) if self.as_target.len() == 1 => {
                            let src = self.subst.values().next().cloned().unwrap_or_default();
                            if self.subst.len() == 1 && src == tgt {
                                Some((**receiver).clone())
                            } else {
                                let t: Type = syn::parse_str(&tgt).unwrap();
                                Some(syn::parse_quote!((#receiver as #t)))
                            }
                        }
                        _ => {
                            self.problems.push("`.as_()` needs exactly one generic parameter with one `AsPrimitive<..>` bound".into());
                            None
                        }
                    }
                } else if (m == "unwrap_or_else" || m == "unwrap_or") && args.len() == 1 || m == "unwrap" && args.is_empty() {
                    // Some(e).unwrap_or_else(..) => e (produced by the from_* rewrite)
                    match &**receiver {
                        Expr::Call(ExprCall { func, args: inner, .. }) if inner.len() == 1 && matches!(&**func, Expr::Path(p) if p.path.is_ident("Some")) => Some(inner[0].clone()),
                        _ => None,
                    }
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(n) = new {
            let n = match n {
                Expr::Paren(p) if matches!(*p.expr, Expr::Path(_) | Expr::Lit(_)) => *p.expr,
                n => n,
            };
            self.note(e, &n);
            *e = n;
        }
    }
}

/// Function names called as plain paths (`helper(..)`) in a function body.
fn callees(f: &ItemFn) -> BTreeSet<String> {
    struct C(BTreeSet<String>);
    impl<'a> Visit<'a> for C {
        fn visit_expr_call(&mut self, c: &'a ExprCall) {
            if let Expr::Path(p) = &*c.func {
                if p.qself.is_none() && p.path.segments.len() == 1 {
                    self.0.insert(p.path.segments[0].ident.to_string());
                }
            }
            syn::visit::visit_expr_call(self, c);
        }
        fn visit_item_fn(&mut self, _: &'a ItemFn) {} // nested fns are extracted separately
    }
    let mut c = C(BTreeSet::new());
    for s in &f.block.stmts {
        c.visit_stmt(s);
    }
    c.0
}

fn specialize(f: &ItemFn, subst: &BTreeMap<String, String>) -> (ItemFn, Vec<String>, Vec<String>) {
    let mut f = f.clone();
    // bounds of substituted params: AsPrimitive<X> targets
    let mut as_target = BTreeMap::new();
    let mut bounds_of = |name: &str, bounds: &syn::punctuated::Punctuated<syn::TypeParamBound, syn::Token![+]>| {
        for b in bounds {
            if let syn::TypeParamBound::Trait(t) = b {
                if let Some(seg) = t.path.segments.last() {
                    if seg.ident == "AsPrimitive" {
                        if let syn::PathArguments::AngleBracketed(a) = &seg.arguments {
                            as_target.insert(name.to_string(), a.args.to_token_stream().to_string());
                        }
                    }
                }
            }
        }
    };
    for p in &f.sig.generics.params {
        if let GenericParam::Type(t) = p {
            if subst.contains_key(&t.ident.to_string()) {
                bounds_of(&t.ident.to_string(), &t.bounds);
            }
        }
    }
    if let Some(w) = &f.sig.generics.where_clause {
        for pr in &w.predicates {
            if let syn::WherePredicate::Type(pt) = pr {
                let n = pt.bounded_ty.to_token_stream().to_string();
                if subst.contains_key(&n) {
                    bounds_of(&n, &pt.bounds);
                }
            }
        }
    }
    // drop the substituted params and their where-predicates
    f.sig.generics.params = f.sig.generics.params.clone().into_iter().filter(|p| !matches!(p, GenericParam::Type(t) if subst.contains_key(&t.ident.to_string()))).collect();
    if let Some(w) = &mut f.sig.generics.where_clause {
        w.predicates = w.predicates.clone().into_iter().filter(|pr| !matches!(pr, syn::WherePredicate::Type(pt) if subst.contains_key(&pt.bounded_ty.to_token_stream().to_string()))).collect();
        if w.predicates.is_empty() {
            f.sig.generics.where_clause = None;
        }
    }
    if f.sig.generics.params.is_empty() {
        f.sig.generics.lt_token = None;
        f.sig.generics.gt_token = None;
    }
    // nested items are not part of the function's code
    f.block.stmts.retain(|s| !matches!(s, syn::Stmt::Item(syn::Item::Fn(_))));
    let mut sp = Spec { subst, as_target, rewrites: vec![], problems: vec![] };
    sp.visit_item_fn_mut(&mut f);
    // anything generic left over
    let text = f.to_token_stream().to_string();
    for p in subst.keys() {
        if text.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == p) {
            sp.problems.push(format!("`{}` still mentions `{p}` after substitution", f.sig.ident));
        }
    }
    if text.contains("num_traits") {
        sp.problems.push(format!("`{}` still uses num_traits", f.sig.ident));
    }
    f.vis = syn::parse_quote!(pub);
    (f, sp.rewrites, sp.problems)
}

pub fn extract(src: &str, name: &str, subst: &BTreeMap<String, String>) -> Value {
    let file = match syn::parse_file(src) {
        Ok(f) => f,
        Err(e) => return json!({ "ok": false, "problems": [format!("parse error: {e}")] }),
    };
    let mut c = Collect::default();
    c.visit_file(&file);
    let root = match find(&c.found, name) {
        Ok(f) => f,
        Err(e) => return json!({ "ok": false, "problems": [e] }),
    };
    let mut out: Vec<(String, ItemFn)> = vec![];
    let mut rewrites = vec![];
    let mut problems = vec![];
    let mut todo = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(f) = todo.pop() {
        if !seen.insert(f.path.join("::")) {
            continue;
        }
        let (g, rw, pr) = specialize(&f.item, subst);
        rewrites.extend(rw.into_iter().map(|r| format!("{}: {r}", f.item.sig.ident)));
        problems.extend(pr);
        for callee in callees(&f.item) {
            // a function of the same file: nested in the same enclosing item, or anywhere unique
            let mut scope = f.path.clone();
            scope.pop();
            let near: Vec<&Found> = c.found.iter().filter(|g| g.path.last() == Some(&callee) && g.path.len() == scope.len() + 1 && g.path.starts_with(&scope)).collect();
            let near = if near.is_empty() { near_inner(&c.found, &f.path, &callee) } else { near };
            let any: Vec<&Found> = c.found.iter().filter(|g| g.path.last() == Some(&callee)).collect();
            match (near.len(), any.len()) {
                (1, _) => todo.push(near[0]),
                (0, 1) => todo.push(any[0]),
                (0, 0) => {} // not defined in this file (std, another module): left as a call
                _ => problems.push(format!("callee `{callee}` is ambiguous in the file")),
            }
        }
        out.push((f.path.join("::"), g));
    }
    out.reverse();
    let code = out.iter().map(|(_, f)| prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items: vec![syn::Item::Fn(f.clone())] })).collect::<Vec<_>>().join("\n");
    json!({
        "ok": problems.is_empty(),
        "problems": problems,
        "fns": out.iter().map(|(p, f)| json!({ "path": p, "name": f.sig.ident.to_string() })).collect::<Vec<_>>(),
        "rewrites": rewrites,
        "code": code,
        "trusted": "each rewrite is what monomorphization does with num_traits for these types (for f32/f64 num_traits forwards to the inherent methods of the same name); everything else is copied token for token",
    })
}

/// functions nested directly inside `path` (a nested fn calling a sibling nested in its parent)
fn near_inner<'a>(all: &'a [Found], path: &[String], callee: &str) -> Vec<&'a Found> {
    all.iter().filter(|g| g.path.last().map(|s| s.as_str()) == Some(callee) && g.path.len() == path.len() + 1 && g.path.starts_with(path)).collect()
}

/// Token-level comparison of two extractions (whitespace and comments do not matter).
/// Signatures of every fn and method in the file, with enclosing item names.
#[derive(Default)]
struct Sigs {
    stack: Vec<String>,
    found: Vec<(Vec<String>, syn::Signature)>,
}
impl<'a> Visit<'a> for Sigs {
    fn visit_item_fn(&mut self, f: &'a ItemFn) {
        self.stack.push(f.sig.ident.to_string());
        self.found.push((self.stack.clone(), f.sig.clone()));
        syn::visit::visit_item_fn(self, f);
        self.stack.pop();
    }
    fn visit_impl_item_fn(&mut self, f: &'a syn::ImplItemFn) {
        self.stack.push(f.sig.ident.to_string());
        self.found.push((self.stack.clone(), f.sig.clone()));
        syn::visit::visit_impl_item_fn(self, f);
        self.stack.pop();
    }
    fn visit_item_impl(&mut self, i: &'a syn::ItemImpl) {
        let name = match &*i.self_ty {
            Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default(),
            _ => String::new(),
        };
        self.stack.push(name);
        syn::visit::visit_item_impl(self, i);
        self.stack.pop();
    }
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        self.stack.push(m.ident.to_string());
        syn::visit::visit_item_mod(self, m);
        self.stack.pop();
    }
}

/// Outputs of a plain-Rust signature, named the way a contract names them: a non-unit return
/// value is `r`; `&mut` parameters (and `&mut self`) by name.
fn sig_outputs(sig: &syn::Signature) -> Vec<String> {
    let mut out = vec![];
    if let syn::ReturnType::Type(_, t) = &sig.output {
        if !matches!(&**t, Type::Tuple(tt) if tt.elems.is_empty()) {
            out.push("r".to_string());
        }
    }
    for a in &sig.inputs {
        match a {
            syn::FnArg::Receiver(r) if r.reference.is_some() && r.mutability.is_some() => out.push("self".into()),
            syn::FnArg::Typed(pt) => {
                if let Type::Reference(r) = &*pt.ty {
                    if r.mutability.is_some() {
                        out.push(pt.pat.to_token_stream().to_string().replace(' ', "").trim_start_matches("mut").to_string());
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// For each contract of a frozen-bound spec: is every output of the fn pinned by an ensures
/// clause, by the same rule region mode applies to the lifted original?
pub fn pin_check(srcs: &[String], spec: &Value) -> Value {
    let mut v = Sigs::default();
    for src in srcs {
        // files that do not parse as plain Rust (e.g. only verus! code) cannot hold the original fn
        if let Ok(file) = syn::parse_file(src) {
            v.stack.clear();
            v.visit_file(&file);
        }
    }
    let mut problems = vec![];
    let mut report = vec![];
    for c in spec.get("contracts").and_then(|c| c.as_array()).cloned().unwrap_or_default() {
        let name = c.get("fn").and_then(|x| x.as_str()).unwrap_or("").to_string();
        let want: Vec<&str> = name.split("::").collect();
        let hits: Vec<&(Vec<String>, syn::Signature)> =
            v.found.iter().filter(|(p, _)| p.len() >= want.len() && p[p.len() - want.len()..].iter().zip(&want).all(|(a, b)| a == b)).collect();
        let [(_, sig)] = hits.as_slice() else {
            problems.push(format!("`{name}`: {} functions with this name in the file", hits.len()));
            continue;
        };
        let outs = sig_outputs(sig);
        let ens: Vec<String> = c.get("ensures").and_then(|x| x.as_array()).map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect()).unwrap_or_default();
        let mut pinned = BTreeMap::new();
        for o in &outs {
            let by: Vec<&String> = ens.iter().filter(|e| crate::verus::pins(e, o, &outs)).collect();
            if by.is_empty() {
                problems.push(format!(
                    "`{name}`: no ensures clause pins output `{o}`. Accepted forms (E, B, C free of outputs): `same({o}, E)`, `same_seq(final({o})@, E)`, \
                     `rabs(fval({o}) - E) <= B`, or `exists|s: f32| R && <pin of {o} given s>` where R is `rabs32(fval32(s) - E) <= B`, `same32(s, E)`, \
                     a conjunction containing one of these, or `if C {{ R1 }} else {{ R2 }}` with each branch such an R (an implication `C ==> R` leaves s free). \
                     Every output needs its own clause; elements of a `&mut` slice the function does not write are outputs too."
                ));
            }
            pinned.insert(o.clone(), by.len());
        }
        report.push(json!({ "fn": name, "outputs": outs, "pinnedBy": pinned }));
    }
    json!({ "ok": problems.is_empty(), "problems": problems, "contracts": report })
}

pub fn same_code(a: &str, b: &str) -> Result<(), String> {
    // both through the same printer, so formatting choices (`{ e }` vs `{ e; }`) do not count
    let norm = |s: &str| -> Result<syn::File, String> {
        let f = syn::parse_file(s).map_err(|e| format!("parse: {e}"))?;
        syn::parse_file(&prettyplease::unparse(&f)).map_err(|e| format!("parse: {e}"))
    };
    let pa = norm(a)?;
    let pb = norm(b)?;
    // every item (functions by name; anything else, e.g. a const the candidate added, by its text)
    let fns = |f: &syn::File| -> BTreeMap<String, String> {
        f.items.iter().map(|i| match i {
            syn::Item::Fn(f) => (f.sig.ident.to_string(), f.to_token_stream().to_string()),
            other => {
                let t = other.to_token_stream().to_string();
                (t.chars().take(60).collect(), t)
            }
        }).collect()
    };
    let (fa, fb) = (fns(&pa), fns(&pb));
    let mut diff = vec![];
    for k in fa.keys().chain(fb.keys()).collect::<BTreeSet<_>>() {
        match (fa.get(k), fb.get(k)) {
            (Some(x), Some(y)) if x == y => {}
            (Some(_), Some(_)) => diff.push(format!("`{k}` differs")),
            (Some(_), None) => diff.push(format!("`{k}` only in the first")),
            (None, Some(_)) => diff.push(format!("`{k}` only in the second")),
            (None, None) => {}
        }
    }
    if diff.is_empty() { Ok(()) } else { Err(diff.join("; ")) }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CANDLE: &str = r#"
impl candle::CustomOp2 for RmsNorm {
    fn cpu_fwd(&self, s1: &CpuStorage) -> Result<(CpuStorage, Shape)> {
        fn inner<T: candle::WithDType + num_traits::Float + num_traits::AsPrimitive<f32> + num_traits::FromPrimitive>(src: &[T]) -> Result<()> {
            fn rms_row<
                T: candle::WithDType
                    + num_traits::Float
                    + num_traits::AsPrimitive<f32>
                    + num_traits::FromPrimitive,
            >(
                src: &[T],
                alpha: &[T],
                n: usize,
                eps: f32,
                dst: &mut [T],
            ) {
                let sum2 = src
                    .iter()
                    .map(|&v| {
                        let v = v.as_();
                        v * v
                    })
                    .sum::<f32>();
                let m = (sum2 / n as f32 + eps).sqrt();
                let m = T::from_f32(m).unwrap_or_else(T::nan);
                for ((d, s), alpha) in dst.iter_mut().zip(src.iter()).zip(alpha) {
                    *d = *s / m * *alpha
                }
            }
            Ok(())
        }
        inner::<f32>(s1)
    }
}
"#;

    fn sub(t: &str) -> BTreeMap<String, String> {
        [("T".to_string(), t.to_string())].into_iter().collect()
    }

    #[test]
    fn candle_rms_row_f32() {
        let r = extract(CANDLE, "rms_row", &sub("f32"));
        assert_eq!(r["ok"], true, "{r}");
        let code = r["code"].as_str().unwrap();
        let want = r#"
pub fn rms_row(src: &[f32], alpha: &[f32], n: usize, eps: f32, dst: &mut [f32]) {
    let sum2 = src.iter().map(|&v| { let v = v; v * v }).sum::<f32>();
    let m = (sum2 / n as f32 + eps).sqrt();
    let m = m;
    for ((d, s), alpha) in dst.iter_mut().zip(src.iter()).zip(alpha) { *d = *s / m * *alpha }
}"#;
        same_code(code, want).unwrap_or_else(|e| panic!("{e}\n{code}"));
        assert_eq!(r["rewrites"].as_array().unwrap().len(), 4, "{r}"); // as_, from_f32 -> Some, T::nan, Some(..).unwrap_or_else
        // path form and ambiguity
        assert_eq!(extract(CANDLE, "inner::rms_row", &sub("f32"))["ok"], true);
        assert_eq!(extract(CANDLE, "RmsNorm::cpu_fwd::inner::rms_row", &sub("f32"))["ok"], true);
        assert_eq!(extract(CANDLE, "nope", &sub("f32"))["ok"], false);
    }

    #[test]
    fn f64_and_casts() {
        // T = f64: `.as_()` targets f32, so it becomes a cast; from_f32 into f64 is not identity
        let r = extract(CANDLE, "rms_row", &sub("f64"));
        assert_eq!(r["ok"], false, "{r}");
        assert!(r["problems"].to_string().contains("from_f32"));
    }

    #[test]
    fn constants_helpers_and_leftovers() {
        let src = r#"
fn helper<T: num_traits::Float>(x: T) -> T { x * T::one() + T::zero() }
fn top<T: num_traits::Float>(v: &[T]) -> T { let mut s = T::zero(); for &x in v { s = s + helper(x); } s.max(T::epsilon()) }
fn odd<T: num_traits::Float + Clone>(x: T) -> T { T::clone(&x) }
"#;
        let r = extract(src, "top", &sub("f32"));
        assert_eq!(r["ok"], true, "{r}");
        let code = r["code"].as_str().unwrap();
        same_code(code, "pub fn helper(x: f32) -> f32 { x * 1.0f32 + 0.0f32 }\npub fn top(v: &[f32]) -> f32 { let mut s = 0.0f32; for &x in v { s = s + helper(x); } s.max(f32::EPSILON) }").unwrap_or_else(|e| panic!("{e}\n{code}"));
        // other T::method calls become the concrete type's function (the compiler checks they exist)
        let r = extract(src, "odd", &sub("f32"));
        assert!(r["code"].as_str().unwrap().contains("f32::clone"), "{r}");
        // same_code catches a change
        assert!(same_code("fn a() -> f32 { 1.0 + 2.0 }", "fn a() -> f32 { 2.0 + 1.0 }").is_err());
        assert!(same_code("fn a() -> f32 { 1.0 + 2.0 }", "fn a() -> f32 {\n  1.0 + 2.0 // c\n}").is_ok());
    }
}
