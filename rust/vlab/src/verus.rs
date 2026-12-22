//! Verus mode: the lifted reference (`vref`), candidate guardrails and the proof stage.
//!
//! Workspace layout (the runner crate is unchanged):
//!   core/src/types.rs      frozen types, inside `verus!`
//!   core/src/reference.rs  the original paste, plain Rust: ground truth for tests and benches
//!   core/src/vref.rs       the lifted reference: the original code plus specs and proofs
//!   core/src/best.rs, core/src/candidate.rs   Verus versions of the module
//!
//! Soundness chain for a proved entry `f`:
//!   1. `vref` erases to exactly the original: `install_vref` compares rustc's expansion of the
//!      two modules item by item (proof code expands to nothing in a normal build);
//!   2. Verus proves `vref::f` with no `requires` and an `ensures` that pins every output to
//!      a single value (`r == E` with E free of outputs);
//!   3. the guard makes `candidate::f` carry the same signature, `requires` and `ensures`
//!      (token-equal), forbids every escape hatch (assume, admit, external, cfg tricks), and
//!      forbids shadowing any name the ensures can refer to, so the ensures mean the same thing;
//!   4. Verus proves `candidate::f`.
//!   Hence candidate::f(x) == E(x) == vref::f(x) == original::f(x) for every input x.
//! Trusted: Verus and Z3, vstd's specifications of std functions, rustc's erasure of ghost code.
use crate::contract::{blank_spans, normalize_item};
use crate::model::*;
use crate::proc;
use proc_macro2::{Span, TokenStream, TokenTree};
use quote::ToTokens;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::time::Duration;
use syn::visit_mut::VisitMut;

pub const VSTD_VERSION: &str = "=0.0.0-2026-12-06-0432";
pub const MAX_LINES: usize = 1500;
pub const CAND_HEADER: &str = "use vstd::prelude::*; use crate::types::*; use crate::vref::*; ";
pub const VREF_HEADER: &str = "use vstd::prelude::*; use crate::types::*; ";

#[derive(Clone, Debug, Default, Serialize, Deserialize, PartialEq)]
#[serde(rename_all = "camelCase")]
pub struct EntrySpec {
    /// Name, parameters, return pattern and type, as normalized tokens.
    pub sig: String,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct VerusInfo {
    /// A lifted reference has been installed (otherwise vref is the plain original).
    pub installed: bool,
    /// Entries inside `verus!` in vref: proved against their spec.
    pub proved: Vec<String>,
    /// Entries left as plain Rust in vref: checked by tests only.
    pub tested_only: Vec<String>,
    /// Public items of vref (visible in candidates through `use crate::vref::*`): name -> tokens.
    pub vref_pub: BTreeMap<String, String>,
    pub specs: BTreeMap<String, EntrySpec>,
    /// The original paste uses `unsafe`, so candidates may too (Verus checks it inside `verus!`).
    #[serde(default)]
    pub allow_unsafe: bool,
}

pub fn verus_bin() -> PathBuf {
    if let Ok(p) = std::env::var("VLAB_VERUS") {
        return p.into();
    }
    if let Some(h) = std::env::var_os("HOME") {
        let p = PathBuf::from(h).join("tools/verus/verus-arm64-macos/verus");
        if p.exists() {
            return p;
        }
    }
    "verus".into()
}

// ------------------------------------------------------------------ parsing

/// A Verus source file split into its parts.
pub struct Split {
    /// Top-level `use` items.
    pub uses: Vec<syn::ItemUse>,
    /// `verus! { ... }` blocks: (macro item span, parsed contents).
    pub blocks: Vec<(Span, verus_syn::File)>,
    /// Every other top-level item: plain Rust that Verus ignores.
    pub plain: Vec<syn::Item>,
    /// Inner doc comments (`//!`): blanked when the module header is prepended.
    pub inner_docs: Vec<Span>,
}

pub fn split(src: &str) -> Result<Split, Violation> {
    let f = syn::parse_file(src).map_err(|e| Violation::new("parse-error", e.span().start().line, e.to_string()))?;
    if let Some(a) = f.attrs.iter().find(|a| !a.path().is_ident("doc")) {
        return Err(Violation::new("attribute", line(a), "inner attributes (`#![...]`) are not allowed"));
    }
    let inner_docs: Vec<Span> = f.attrs.iter().map(syn::spanned::Spanned::span).collect();
    let (mut uses, mut blocks, mut plain) = (vec![], vec![], vec![]);
    for it in f.items {
        match it {
            syn::Item::Use(u) => uses.push(u),
            syn::Item::Macro(m) if m.mac.path.is_ident("verus") => {
                let sp = syn::spanned::Spanned::span(&m);
                let inner: verus_syn::File = verus_syn::parse2(m.mac.tokens.clone())
                    .map_err(|e| Violation::new("parse-error", e.span().start().line, format!("inside verus!: {e}")))?;
                blocks.push((sp, inner));
            }
            other => plain.push(other),
        }
    }
    Ok(Split { uses, blocks, plain, inner_docs })
}

fn line<T: syn::spanned::Spanned>(t: &T) -> usize {
    t.span().start().line
}
fn vline<T: verus_syn::spanned::Spanned>(t: &T) -> usize {
    t.span().start().line
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    Exec,
    Spec,
    Proof,
    Other,
}

pub struct VItem<'a> {
    pub name: Option<String>,
    pub kind: Kind,
    pub public: bool,
    pub item: &'a verus_syn::Item,
}

fn vtoks<T: ToTokens>(t: &T) -> String {
    t.to_token_stream().to_string()
}

pub fn vitems(f: &verus_syn::File) -> Vec<VItem<'_>> {
    use verus_syn::{FnMode, Item, Visibility};
    let public = |v: &Visibility| matches!(v, Visibility::Public(_));
    f.items
        .iter()
        .map(|it| {
            let (name, kind, pubv) = match it {
                Item::Fn(f) => {
                    let k = match f.sig.mode {
                        FnMode::Spec(_) | FnMode::SpecChecked(_) => Kind::Spec,
                        FnMode::Proof(_) | FnMode::ProofAxiom(_) => Kind::Proof,
                        _ => Kind::Exec,
                    };
                    (Some(f.sig.ident.to_string()), k, public(&f.vis))
                }
                Item::Const(c) => (Some(c.ident.to_string()), Kind::Other, public(&c.vis)),
                Item::Static(c) => (Some(c.ident.to_string()), Kind::Other, public(&c.vis)),
                Item::Struct(s) => (Some(s.ident.to_string()), Kind::Other, public(&s.vis)),
                Item::Enum(s) => (Some(s.ident.to_string()), Kind::Other, public(&s.vis)),
                Item::Type(s) => (Some(s.ident.to_string()), Kind::Other, public(&s.vis)),
                Item::Trait(s) => (Some(s.ident.to_string()), Kind::Other, public(&s.vis)),
                Item::Mod(s) => (Some(s.ident.to_string()), Kind::Other, public(&s.vis)),
                Item::Macro(m) => (m.ident.as_ref().map(|i| i.to_string()), Kind::Other, false),
                _ => (None, Kind::Other, false),
            };
            VItem { name, kind, public: pubv, item: it }
        })
        .collect()
}

pub(crate) fn entry_spec(f: &verus_syn::ItemFn) -> EntrySpec {
    use verus_syn::ReturnType;
    let inputs: Vec<String> = f.sig.inputs.iter().map(vtoks).collect();
    let ret = match &f.sig.output {
        ReturnType::Default => "()".to_string(),
        ReturnType::Type(_, _, pat, ty) => match pat {
            Some(p) => format!("({} : {})", vtoks(&p.1), vtoks(ty)),
            None => vtoks(ty),
        },
    };
    let sig = format!("fn {}{} ({}) -> {}", f.sig.ident, vtoks(&f.sig.generics), inputs.join(" , "), ret);
    let list = |s: Option<&verus_syn::Specification>| s.map(|s| s.exprs.iter().map(vtoks).collect()).unwrap_or_default();
    EntrySpec {
        sig,
        requires: list(f.sig.spec.requires.as_ref().map(|r| &r.exprs)),
        ensures: list(f.sig.spec.ensures.as_ref().map(|r| &r.exprs)),
    }
}

/// Names of a function's outputs: the named return value and every `&mut` parameter.
pub(crate) fn outputs(f: &verus_syn::ItemFn) -> Result<Vec<String>, String> {
    use verus_syn::{FnArgKind, ReturnType, Type};
    let mut out = vec![];
    if let ReturnType::Type(_, _, pat, ty) = &f.sig.output {
        let unit = matches!(&**ty, Type::Tuple(t) if t.elems.is_empty());
        match pat {
            Some(p) if !unit => out.push(vtoks(&p.1)),
            None if !unit => return Err("name the return value, e.g. `-> (r: u64)`, so the ensures can describe it".into()),
            _ => {}
        }
    }
    for a in &f.sig.inputs {
        if let FnArgKind::Receiver(r) = &a.kind {
            if r.reference.is_some() && r.mutability.is_some() {
                out.push("self".to_string());
            }
        }
        if let FnArgKind::Typed(pt) = &a.kind {
            if let Type::Reference(r) = &*pt.ty {
                if r.mutability.is_some() {
                    out.push(vtoks(&pt.pat));
                }
            }
            // `Tracked(t): Tracked<&mut Trace>`: the atomic trace is an output too
            if let Some(name) = tracked_mut_param(pt) {
                out.push(name);
            }
        }
    }
    Ok(out)
}

/// `Tracked(t): Tracked<&mut T>` -> `t`.
pub(crate) fn tracked_mut_param(pt: &verus_syn::PatType) -> Option<String> {
    use verus_syn::{GenericArgument, PathArguments, Type};
    let Type::Path(tp) = &*pt.ty else { return None };
    let seg = tp.path.segments.last()?;
    if seg.ident != "Tracked" {
        return None;
    }
    let PathArguments::AngleBracketed(ab) = &seg.arguments else { return None };
    let mutable = ab.args.iter().any(|a| matches!(a, GenericArgument::Type(Type::Reference(r)) if r.mutability.is_some()));
    if !mutable {
        return None;
    }
    let toks = vtoks(&pt.pat).replace(' ', "");
    let inner = toks.strip_prefix("Tracked(")?.strip_suffix(')')?.trim_start_matches("mut").to_string();
    Some(inner)
}

/// Does `ts` mention identifier `name` outside `old(...)`?
fn mentions(ts: TokenStream, name: &str) -> bool {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut i = 0;
    while i < toks.len() {
        match &toks[i] {
            TokenTree::Ident(id) if id == "old" => {
                if matches!(toks.get(i + 1), Some(TokenTree::Group(_))) {
                    i += 2;
                    continue;
                }
            }
            TokenTree::Ident(id) if id == name => return true,
            TokenTree::Group(g) => {
                if mentions(g.stream(), name) {
                    return true;
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// `clause` has the form `LHS == RHS` where LHS is the output `o` (optionally viewed with `@`,
/// dereferenced, or wrapped in `final(..)`) and RHS does not mention any output.
/// Error-bound float contracts (`rabs(fval(o) - E) <= B`) count as pins only when the user opted in
/// (`--float-tolerance`): they allow the candidate to return a different float within the bound.
pub(crate) static FLOAT_TOLERANCE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn split_top_comma(ts: TokenStream) -> Option<(String, TokenStream)> {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let i = toks.iter().position(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ','))?;
    let lhs = toks[..i].iter().map(|t| t.to_string()).collect::<Vec<_>>().join("").replace(' ', "");
    Some((lhs, toks[i + 1..].iter().cloned().collect()))
}

/// `same(o, E)`: o is the IEEE result E (bit-identical, or both NaN; Rust does not fix NaN bits).
/// `same_seq(o@, E)`: the same for a sequence of floats (a slice or Vec output).
fn pins_same(toks: &[TokenTree], o: &str, outs: &[String]) -> bool {
    let [TokenTree::Ident(f), TokenTree::Group(g)] = toks else { return false };
    if g.delimiter() != proc_macro2::Delimiter::Parenthesis {
        return false;
    }
    let ok_lhs: Vec<String> = if f == "same" || f == "same32" {
        vec![o.to_string(), format!("*{o}")]
    } else if f == "same_seq" || f == "same_seq32" {
        vec![format!("{o}@"), format!("(*{o})@"), format!("final({o})@")]
    } else {
        return false;
    };
    let Some((lhs, rhs)) = split_top_comma(g.stream()) else { return false };
    ok_lhs.contains(&lhs) && !outs.iter().any(|x| mentions(rhs.clone(), x))
}

/// `exists|v: f32| R && C`: some float v satisfies R, which restricts v to a bound
/// `rabs32(fval32(v) - E) <= B` or an exact value (see `constrains`; E and B mention neither
/// outputs nor v), and C pins the output `o` given v (C may itself be such a clause). For a reordered sum feeding unchanged code: the sum may move within the bound, the
/// rest is computed exactly as the original computes it from that sum.
pub(crate) fn witness_bound(clause: &str, o: &str, outs: &[String]) -> bool {
    let Ok(ts) = clause.parse::<TokenStream>() else { return false };
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let (Some(TokenTree::Ident(ex)), Some(TokenTree::Punct(b1)), Some(TokenTree::Ident(v)), Some(TokenTree::Punct(colon)), Some(TokenTree::Ident(ty)), Some(TokenTree::Punct(b2))) =
        (toks.first(), toks.get(1), toks.get(2), toks.get(3), toks.get(4), toks.get(5))
    else {
        return false;
    };
    if ex != "exists" || b1.as_char() != '|' || colon.as_char() != ':' || b2.as_char() != '|' || (ty != "f32" && ty != "f64") {
        return false;
    }
    let mut body: Vec<TokenTree> = toks[6..].to_vec();
    if let [TokenTree::Group(g)] = body.as_slice() {
        if g.delimiter() == proc_macro2::Delimiter::Parenthesis {
            body = g.stream().into_iter().collect();
        }
    }
    let v = v.to_string();
    let mut outs_v = outs.to_vec();
    outs_v.push(v.clone());
    // the constraint on v: everything before the last top-level `&&` that is followed by a pin of o
    let splits: Vec<usize> = (0..body.len().saturating_sub(1))
        .filter(|&i| matches!((&body[i], &body[i + 1]), (TokenTree::Punct(a), TokenTree::Punct(b)) if a.as_char() == '&' && b.as_char() == '&' && a.spacing() == proc_macro2::Spacing::Joint))
        .collect();
    splits.iter().rev().any(|&k| {
        let first: Vec<TokenTree> = body[..k].to_vec();
        // a top-level quantifier's scope runs to the end of the clause: never split through it
        if first.iter().any(|t| matches!(t, TokenTree::Ident(i) if i == "exists" || i == "forall" || i == "choose")) {
            return false;
        }
        let rest: TokenStream = body[k + 2..].iter().cloned().collect();
        constrains(&first, &v, &outs_v) && pins(&rest.to_string(), o, outs)
    })
}

/// Does `t` restrict the witness v to a bound or an exact value, whatever else holds?
/// * `rabs(fval(v) - E) <= B` or `same(v, E)` (E, B free of outputs and v);
/// * `A && B && ..` where some conjunct restricts v and the others mention no outputs
///   (they can only narrow v further: `fin32(v)`, `!neg32(v)`, ..);
/// * `if C { A } else { B }` (also `else if`) where C mentions no outputs or v and every branch
///   restricts v. (`C ==> A` does not: v would be free when C is false.)
fn constrains(t: &[TokenTree], v: &str, outs_v: &[String]) -> bool {
    let mut t = t.to_vec();
    while let [TokenTree::Group(g)] = t.as_slice() {
        if g.delimiter() != proc_macro2::Delimiter::Parenthesis {
            break;
        }
        t = g.stream().into_iter().collect();
    }
    if t.is_empty() {
        return false;
    }
    let ts: TokenStream = t.iter().cloned().collect();
    let text = ts.to_string();
    if float_bound(&text, v, outs_v) || pins_same(&t, v, outs_v) {
        return true;
    }
    // if C { A } else { B }
    if matches!(&t[0], TokenTree::Ident(i) if i == "if") {
        let Some(bi) = t.iter().position(|x| matches!(x, TokenTree::Group(g) if g.delimiter() == proc_macro2::Delimiter::Brace)) else { return false };
        let cond: TokenStream = t[1..bi].iter().cloned().collect();
        if cond.is_empty() || outs_v.iter().any(|x| mentions(cond.clone(), x)) {
            return false;
        }
        let TokenTree::Group(a) = &t[bi] else { return false };
        let a: Vec<TokenTree> = a.stream().into_iter().collect();
        let after = &t[bi + 1..];
        let b_ok = match after {
            [TokenTree::Ident(e), TokenTree::Group(b)] if e == "else" && b.delimiter() == proc_macro2::Delimiter::Brace => {
                constrains(&b.stream().into_iter().collect::<Vec<_>>(), v, outs_v)
            }
            [TokenTree::Ident(e), rest @ ..] if e == "else" && matches!(rest.first(), Some(TokenTree::Ident(i)) if i == "if") => constrains(rest, v, outs_v),
            _ => false,
        };
        return b_ok && constrains(&a, v, outs_v);
    }
    // conjunction
    let mut parts: Vec<Vec<TokenTree>> = vec![vec![]];
    let mut i = 0;
    while i < t.len() {
        if i + 1 < t.len() && matches!((&t[i], &t[i + 1]), (TokenTree::Punct(a), TokenTree::Punct(b)) if a.as_char() == '&' && b.as_char() == '&' && a.spacing() == proc_macro2::Spacing::Joint) {
            parts.push(vec![]);
            i += 2;
        } else {
            parts.last_mut().unwrap().push(t[i].clone());
            i += 1;
        }
    }
    if parts.len() < 2 || parts.iter().any(|p| p.is_empty()) {
        return false;
    }
    let outs: Vec<String> = outs_v.iter().filter(|x| *x != v).cloned().collect();
    parts.iter().any(|p| constrains(p, v, outs_v))
        && parts.iter().all(|p| !outs.iter().any(|x| mentions(p.iter().cloned().collect(), x)))
}

/// `rabs(fval(o) - E) <= B` with E, B free of outputs (f32: `rabs32`, `fval32`).
pub(crate) fn float_bound(clause: &str, o: &str, outs: &[String]) -> bool {
    let Ok(ts) = clause.parse::<TokenStream>() else { return false };
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let (Some(TokenTree::Ident(f)), Some(TokenTree::Group(g)), Some(TokenTree::Punct(lt)), Some(TokenTree::Punct(eq))) = (toks.first(), toks.get(1), toks.get(2), toks.get(3)) else {
        return false;
    };
    if (f != "rabs" && f != "rabs32") || lt.as_char() != '<' || eq.as_char() != '=' {
        return false;
    }
    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
    let (Some(TokenTree::Ident(fv)), Some(TokenTree::Group(arg)), Some(TokenTree::Punct(minus))) = (inner.first(), inner.get(1), inner.get(2)) else {
        return false;
    };
    let a = arg.stream().to_string().replace(' ', "");
    let e: TokenStream = inner[3..].iter().cloned().collect();
    let b: TokenStream = toks[4..].iter().cloned().collect();
    (fv == "fval" || fv == "fval32") && (a == o || a == format!("*{o}")) && minus.as_char() == '-' && !inner[3..].is_empty() && !toks[4..].is_empty()
        && !outs.iter().any(|x| mentions(e.clone(), x) || mentions(b.clone(), x))
}

pub(crate) fn pins(clause: &str, o: &str, outs: &[String]) -> bool {
    let Ok(ts) = clause.parse::<TokenStream>() else { return false };
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    if pins_same(&toks, o, outs) {
        return true;
    }
    if FLOAT_TOLERANCE.load(std::sync::atomic::Ordering::Relaxed) && (float_bound(clause, o, outs) || witness_bound(clause, o, outs)) {
        return true;
    }
    // first top-level `==` that is not part of `==>` / `===` / `<==>`
    let mut split = None;
    for i in 0..toks.len().saturating_sub(1) {
        if let (TokenTree::Punct(a), TokenTree::Punct(b)) = (&toks[i], &toks[i + 1]) {
            let prev_is_op = i > 0 && matches!(&toks[i - 1], TokenTree::Punct(p) if p.spacing() == proc_macro2::Spacing::Joint);
            let next_is_op = matches!(toks.get(i + 2), Some(TokenTree::Punct(p)) if p.as_char() == '>' || p.as_char() == '=');
            if a.as_char() == '=' && b.as_char() == '=' && !prev_is_op && !next_is_op {
                split = Some(i);
                break;
            }
        }
    }
    let Some(i) = split else { return false };
    let lhs: String = toks[..i].iter().map(|t| t.to_string()).collect::<Vec<_>>().join("").replace(' ', "");
    let ok_lhs = [o.to_string(), format!("{o}@"), format!("*{o}"), format!("(*{o})@"), format!("final({o})"), format!("final({o})@"), format!("final({o}).vopt_events()")];
    if !ok_lhs.contains(&lhs) {
        return false;
    }
    let rhs: TokenStream = toks[i + 2..].iter().cloned().collect();
    !outs.iter().any(|x| mentions(rhs.clone(), x))
}

// ------------------------------------------------------------------ erasure check

struct DropEmptyBlocks;
impl VisitMut for DropEmptyBlocks {
    fn visit_block_mut(&mut self, b: &mut syn::Block) {
        b.stmts.retain(|s| {
            !matches!(s, syn::Stmt::Expr(syn::Expr::Block(eb), _) if eb.block.stmts.is_empty() && eb.label.is_none() && eb.attrs.is_empty())
        });
        syn::visit_mut::visit_block_mut(self, b);
    }
}

fn norm_expanded(it: &syn::Item) -> Option<(String, String)> {
    let mut it = it.clone();
    match &mut it {
        syn::Item::Use(_) | syn::Item::ExternCrate(_) => return None,
        syn::Item::Fn(f) => {
            f.attrs.clear();
            f.vis = syn::Visibility::Inherited;
        }
        syn::Item::Const(c) => {
            c.attrs.clear();
            c.vis = syn::Visibility::Inherited;
        }
        syn::Item::Static(c) => {
            c.attrs.clear();
            c.vis = syn::Visibility::Inherited;
        }
        syn::Item::Struct(c) => {
            c.attrs.clear();
            c.vis = syn::Visibility::Inherited;
        }
        syn::Item::Enum(c) => {
            c.attrs.clear();
            c.vis = syn::Visibility::Inherited;
        }
        syn::Item::Impl(c) => c.attrs.clear(),
        _ => {}
    }
    DropEmptyBlocks.visit_item_mut(&mut it);
    let name = crate::contract::item_name(&it).unwrap_or_else(|| "impl".into());
    Some((name, it.to_token_stream().to_string()))
}

/// rustc's expansion of the core crate (a normal build: ghost code is erased).
fn expand(ws: &Path) -> Result<syn::File, String> {
    let o = proc::run_env(
        "cargo",
        &["rustc", "-p", "vlab_core", "--lib", "-q", "--", "-Zunpretty=expanded"],
        ws,
        Duration::from_secs(300),
        false,
        &[("RUSTC_BOOTSTRAP", "1")],
    );
    if o.status != Some(0) {
        return Err(format!("expansion failed:\n{}", tail(&o.stderr, 4000)));
    }
    syn::parse_file(&o.stdout).map_err(|e| format!("could not parse rustc's expansion: {e}"))
}

/// Executable code of modules of the core crate after erasing ghost code (no `use` items),
/// as source text, for change detection. One expansion serves every module asked for.
pub fn erased_sources(ws: &Path, modules: &[&str]) -> Option<Vec<String>> {
    let f = expand(ws).ok()?;
    modules
        .iter()
        .map(|m| {
            let items: Vec<syn::Item> = module_items(&f, m)?
                .iter()
                .filter(|i| !matches!(i, syn::Item::Use(_) | syn::Item::ExternCrate(_)))
                .cloned()
                .map(|mut i| {
                    DropEmptyBlocks.visit_item_mut(&mut i);
                    i
                })
                .collect();
            Some(prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items }))
        })
        .collect()
}

fn module_items<'a>(f: &'a syn::File, name: &str) -> Option<&'a Vec<syn::Item>> {
    f.items.iter().find_map(|i| match i {
        syn::Item::Mod(m) if m.ident == name => m.content.as_ref().map(|c| &c.1),
        _ => None,
    })
}

/// Item-by-item comparison of the erased `vref` against the original. Empty = identical.
fn erasure_diff(ws: &Path) -> Result<Vec<String>, String> {
    let f = expand(ws)?;
    let get = |m: &str| -> Result<BTreeMap<String, Vec<String>>, String> {
        let items = module_items(&f, m).ok_or_else(|| format!("module `{m}` missing from the expansion"))?;
        let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for it in items {
            if let Some((n, t)) = norm_expanded(it) {
                out.entry(n).or_default().push(t);
            }
        }
        for v in out.values_mut() {
            v.sort();
        }
        Ok(out)
    };
    let (orig, lifted) = (get("reference")?, get("vref")?);
    let mut diffs = vec![];
    for (n, t) in &orig {
        match lifted.get(n) {
            None => diffs.push(format!("`{n}` from the original is missing from the lifted reference")),
            Some(l) if l != t => diffs.push(format!(
                "`{n}`: the executable code differs from the original (only proof annotations may be added).\n  original: {}\n  lifted:   {}",
                clip(&t.join(" "), 600),
                clip(&l.join(" "), 600)
            )),
            _ => {}
        }
    }
    for n in lifted.keys() {
        if !orig.contains_key(n) {
            diffs.push(format!("`{n}` is executable code that is not in the original; the lifted reference may only add spec and proof functions"));
        }
    }
    Ok(diffs)
}

// ------------------------------------------------------------------ banned constructs

const BANNED_PATHS: &[&str] = &["std::fs", "std::net", "std::process", "std::env", "std::io", "std::thread", "std::time", "std::os"];

fn banned_ident(s: &str) -> Option<&'static str> {
    Some(match s {
        "assume" | "admit" | "uninterp" | "axiom" => "unproved assumptions are not allowed",
        _ if s.starts_with("assume_") => "unproved assumptions are not allowed",
        _ if s.starts_with("external") => "`external` items are not verified and are not allowed",
        "exec_allows_no_decreases_clause" => "every loop and recursion must have a `decreases` clause (termination is part of equivalence)",
        "cfg" | "cfg_attr" | "verus_only" | "verus_keep_ghost" | "verus_keep_ghost_body" => {
            "conditional compilation is not allowed (the verified and compiled code must be the same)"
        }
        "include" | "include_str" | "include_bytes" | "env" | "option_env" | "asm" | "global_asm" | "naked_asm" => "not allowed",
        "macro_rules" | "extern" | "no_mangle" | "export_name" | "link_section" | "thread_local" => "not allowed",
        "println" | "print" | "eprintln" | "eprint" | "dbg" => "I/O is not allowed",
        _ => return None,
    })
}

fn scan_banned(ts: TokenStream, allow_unsafe: bool, out: &mut Vec<Violation>) {
    for t in ts {
        match t {
            TokenTree::Ident(id) => {
                let s = id.to_string();
                if let Some(why) = banned_ident(&s) {
                    out.push(Violation::new("banned", id.span().start().line, format!("`{s}`: {why}")));
                } else if s == "unsafe" && !allow_unsafe {
                    out.push(Violation::new("banned", id.span().start().line, "`unsafe` is not allowed: the original has no unsafe code"));
                }
            }
            TokenTree::Group(g) => scan_banned(g.stream(), allow_unsafe, out),
            _ => {}
        }
    }
}

fn scan_paths(src_tokens: &str, out: &mut Vec<Violation>) {
    let compact = src_tokens.replace(' ', "");
    for p in BANNED_PATHS {
        if compact.contains(p) {
            out.push(Violation::new("banned", 1, format!("`{p}` is not allowed")));
        }
    }
}

/// Banned constructs and paths in a token stream (assumptions, external code, cfg, I/O, ...).
pub fn banned_violations(ts: TokenStream, allow_unsafe: bool) -> Vec<Violation> {
    let mut out = vec![];
    let text = ts.to_string();
    scan_banned(ts, allow_unsafe, &mut out);
    scan_paths(&text, &mut out);
    out
}

fn use_is_kept(u: &syn::ItemUse) -> bool {
    let s = u.tree.to_token_stream().to_string().replace(' ', "");
    s.starts_with("vstd::") && s != "vstd::prelude::*" && !s.contains(" as ") && !s.contains("as")
}

// ------------------------------------------------------------------ install vref

pub struct VrefResult {
    pub violations: Vec<Violation>,
    pub info: Option<VerusInfo>,
}

/// Check a lifted reference, install it as `core/src/vref.rs` and record its specs.
/// The Verus proof of vref itself is a separate step (`vlab verus --module vref`).
pub fn install_vref(ws: &Path, src: &str, an: &Analysis) -> VrefResult {
    let mut v = vec![];
    let allow_unsafe = an.reference_rs.contains("unsafe");
    let sp = match split(src) {
        Ok(s) => s,
        Err(e) => return VrefResult { violations: vec![e], info: None },
    };
    let ts: TokenStream = src.parse().unwrap_or_default();
    scan_banned(ts, allow_unsafe, &mut v);
    scan_paths(&src.parse::<TokenStream>().map(|t| t.to_string()).unwrap_or_default(), &mut v);

    let entry_names: BTreeSet<String> = an.entries.iter().map(|e| e.name.clone()).collect();
    let mut info = VerusInfo { installed: true, allow_unsafe, ..Default::default() };
    for (_, f) in &sp.blocks {
        for vi in vitems(f) {
            let Some(n) = vi.name.clone() else { continue };
            if vi.public {
                info.vref_pub.insert(n.clone(), vtoks(vi.item));
            }
            if matches!(vi.kind, Kind::Spec | Kind::Proof) && !vi.public {
                v.push(Violation::new("vref-visibility", vline(vi.item), format!("`{n}`: spec and proof functions in the lifted reference must be `pub` so candidates can use them")));
            }
            if vi.kind == Kind::Exec && entry_names.contains(&n) {
                let verus_syn::Item::Fn(f) = vi.item else { continue };
                let spec = entry_spec(f);
                if !spec.requires.is_empty() {
                    v.push(Violation::new("vref-requires", vline(f), format!("`{n}` is an entry point and must accept every input: remove its `requires` (handle all inputs, as the original does)")));
                }
                match outputs(f) {
                    Err(e) => v.push(Violation::new("vref-ensures", vline(f), format!("`{n}`: {e}"))),
                    Ok(outs) => {
                        for o in &outs {
                            if !spec.ensures.iter().any(|c| pins(c, o, &outs)) {
                                v.push(Violation::new(
                                    "vref-ensures",
                                    vline(f),
                                    format!("`{n}`: the ensures must determine `{o}` exactly: add a clause `{o} == <spec expression of the inputs>` (or `{o}@ == ...`); a weaker property would let a different implementation pass"),
                                ));
                            }
                        }
                    }
                }
                info.proved.push(n.clone());
                info.specs.insert(n, spec);
            }
        }
    }
    for e in &an.entries {
        if !info.proved.contains(&e.name) {
            info.tested_only.push(e.name.clone());
        }
    }
    // Write it and compare the erased code with the original.
    let lines = src.lines().count();
    if lines > MAX_LINES {
        v.push(Violation::new("max-lines", MAX_LINES, format!("{lines} lines; the maximum is {MAX_LINES}")));
    }
    if !v.is_empty() {
        return VrefResult { violations: v, info: None };
    }
    let mut spans: Vec<Span> = sp.uses.iter().filter(|u| !use_is_kept(u)).map(syn::spanned::Spanned::span).collect();
    spans.extend(sp.inner_docs.iter().copied());
    let body = format!("{VREF_HEADER}{}", blank_spans(src, &spans));
    let path = ws.join("core/src/vref.rs");
    let old = std::fs::read_to_string(&path).ok();
    if let Err(e) = std::fs::write(&path, &body) {
        return VrefResult { violations: vec![Violation::new("io", 1, e.to_string())], info: None };
    }
    match erasure_diff(ws) {
        Ok(d) if d.is_empty() => {}
        Ok(d) => {
            for x in d {
                v.push(Violation::new("vref-erasure", 1, x));
            }
        }
        Err(e) => v.push(Violation::new("vref-compile", 1, e)),
    }
    if !v.is_empty() {
        if let Some(o) = old {
            let _ = std::fs::write(&path, o);
        }
        return VrefResult { violations: v, info: None };
    }
    // The lifted reference is also the first candidate and the first best.
    let _ = std::fs::write(ws.join("core/src/candidate.rs"), &body);
    let _ = std::fs::write(ws.join("core/src/best.rs"), &body);
    let _ = std::fs::write(ws.join("vref.src.rs"), src);
    VrefResult { violations: vec![], info: Some(info) }
}

// ------------------------------------------------------------------ candidate guard

pub struct GuardResult {
    pub violations: Vec<Violation>,
    pub module: Option<String>,
}

pub fn guard(src: &str, an: &Analysis, info: &VerusInfo) -> GuardResult {
    let mut v = vec![];
    let lines = src.lines().count();
    if lines > MAX_LINES {
        v.push(Violation::new("max-lines", MAX_LINES, format!("{lines} lines; the maximum is {MAX_LINES}")));
    }
    let sp = match split(src) {
        Ok(s) => s,
        Err(e) => return GuardResult { violations: vec![e], module: None },
    };
    let ts: TokenStream = src.parse().unwrap_or_default();
    scan_banned(ts.clone(), info.allow_unsafe, &mut v);
    scan_paths(&ts.to_string(), &mut v);

    let entries: BTreeSet<&str> = an.entries.iter().map(|e| e.name.as_str()).collect();
    let frozen: BTreeMap<&str, &str> = an.frozen.iter().map(|f| (f.name.as_str(), f.tokens.as_str())).collect();
    let mut strip: Vec<Span> = sp.uses.iter().filter(|u| !use_is_kept(u)).map(syn::spanned::Spanned::span).collect();
    strip.extend(sp.inner_docs.iter().copied());
    let mut seen_entries: BTreeMap<String, bool> = BTreeMap::new(); // name -> inside verus!

    // plain (outside verus!) items: only tested-only entries and private helpers
    for it in &sp.plain {
        let name = crate::contract::item_name(it);
        if let Some(n) = &name {
            if let Some(ft) = frozen.get(n.as_str()) {
                if normalize_item(it) == *ft {
                    strip.push(syn::spanned::Spanned::span(it));
                } else {
                    v.push(Violation::new("frozen-type", line(it), format!("`{n}` is frozen (it is in a signature); it must not be redefined")));
                }
                continue;
            }
            if info.vref_pub.contains_key(n) && !entries.contains(n.as_str()) {
                v.push(Violation::new("shadowing", line(it), format!("`{n}` is defined by the lifted reference; use it, do not redefine it (pick another name for a new helper)")));
            }
            if entries.contains(n.as_str()) {
                if info.proved.contains(n) {
                    v.push(Violation::new("outside-verus", line(it), format!("`{n}` is proved in the reference, so it must be inside `verus! {{ }}` with its ensures")));
                }
                seen_entries.insert(n.clone(), false);
            } else if matches!(crate::contract::item_vis(it), Some(syn::Visibility::Public(_))) {
                v.push(Violation::new("new-pub-item", line(it), format!("`{n}` must not be `pub`; only the original entry points may be public")));
            }
        }
        if matches!(it, syn::Item::Mod(_) | syn::Item::Trait(_) | syn::Item::Impl(syn::ItemImpl { trait_: Some(_), .. })) {
            v.push(Violation::new("item-kind", line(it), "modules, traits and trait impls are not allowed in a candidate"));
        }
    }

    for (_, f) in &sp.blocks {
        for vi in vitems(f) {
            if let verus_syn::Item::Use(u) = vi.item {
                let s = vtoks(&u.tree).replace(' ', "");
                if !s.starts_with("vstd::") || s.contains("as") {
                    strip_v(&mut strip, vi.item);
                }
                continue;
            }
            if let verus_syn::Item::Impl(im) = vi.item {
                if im.trait_.is_some() {
                    v.push(Violation::new("item-kind", vline(vi.item), "trait impls are not allowed in a candidate"));
                }
                if let Some(n) = last_ident(&vtoks(&im.self_ty)) {
                    if frozen.contains_key(n.as_str()) || info.vref_pub.contains_key(&n) {
                        v.push(Violation::new("item-kind", vline(vi.item), format!("`impl {n}`: frozen and reference types cannot get new methods in a candidate")));
                    }
                }
                continue;
            }
            if matches!(vi.item, verus_syn::Item::Mod(_) | verus_syn::Item::Trait(_)) {
                v.push(Violation::new("item-kind", vline(vi.item), "modules and traits are not allowed in a candidate"));
                continue;
            }
            let Some(n) = vi.name.clone() else { continue };
            if let Some(ft) = frozen.get(n.as_str()) {
                let same = syn::parse_str::<syn::Item>(&vtoks(vi.item)).map(|i| normalize_item(&i) == *ft).unwrap_or(false);
                if same {
                    strip_v(&mut strip, vi.item);
                } else {
                    v.push(Violation::new("frozen-type", vline(vi.item), format!("`{n}` is frozen (it is in a signature); it must not be redefined")));
                }
                continue;
            }
            if entries.contains(n.as_str()) && vi.kind == Kind::Exec {
                seen_entries.insert(n.clone(), true);
                let verus_syn::Item::Fn(fun) = vi.item else { continue };
                if !matches!(fun.vis, verus_syn::Visibility::Public(_)) {
                    v.push(Violation::new("signature", vline(fun), format!("`{n}` must stay `pub`")));
                }
                if let Some(want) = info.specs.get(&n) {
                    let got = entry_spec(fun);
                    if got.sig != want.sig {
                        v.push(Violation::new("signature", vline(fun), format!("`{n}` must keep exactly the reference signature `{}` (got `{}`)", want.sig, got.sig)));
                    }
                    if got.requires != want.requires || got.ensures != want.ensures {
                        v.push(Violation::new(
                            "spec-changed",
                            vline(fun),
                            format!(
                                "`{n}` must keep exactly the reference's requires/ensures (they define correctness):\n  requires: {:?}\n  ensures:  {:?}",
                                want.requires, want.ensures
                            ),
                        ));
                    }
                }
                continue;
            }
            if let Some(t) = info.vref_pub.get(&n) {
                if *t == vtoks(vi.item) {
                    strip_v(&mut strip, vi.item); // identical copy of a reference item: use the original
                } else {
                    v.push(Violation::new("shadowing", vline(vi.item), format!("`{n}` is defined by the lifted reference; use it, do not redefine it (pick another name for a new helper or lemma)")));
                }
                continue;
            }
            if vi.public {
                v.push(Violation::new("new-pub-item", vline(vi.item), format!("`{n}` must not be `pub`; only the original entry points may be public")));
            }
        }
    }
    for e in &an.entries {
        if !seen_entries.contains_key(&e.name) {
            v.push(Violation::new("missing-pub-fn", 1, format!("`pub fn {}` is missing; every entry point must be kept", e.name)));
        }
    }
    if !v.is_empty() {
        return GuardResult { violations: v, module: None };
    }
    GuardResult { violations: v, module: Some(format!("{CAND_HEADER}{}", blank_spans(src, &strip))) }
}

fn strip_v(strip: &mut Vec<Span>, it: &verus_syn::Item) {
    strip.push(verus_syn::spanned::Spanned::span(it));
}

fn last_ident(s: &str) -> Option<String> {
    s.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|w| !w.is_empty()).last().map(|w| w.to_string())
}

// ------------------------------------------------------------------ proof stage

pub struct VerifyOpts {
    pub timeout: Duration,
    pub rlimit: f64,
    pub threads: u32,
}

/// Verify one module of the core crate (`vref` or `candidate`).
pub fn verify(ws: &Path, module: &str, opts: &VerifyOpts) -> Value {
    let bin = verus_bin();
    let rl = opts.rlimit.to_string();
    let th = opts.threads.to_string();
    let args = [
        "core/src/lib.rs",
        "--crate-type=lib",
        "--crate-name=vlab_core",
        "--edition=2021",
        "--verify-module",
        module,
        "--output-json",
        "--expand-errors",
        "--rlimit",
        &rl,
        "--num-threads",
        &th,
        "--time",
    ];
    let o = proc::run(bin.to_str().unwrap_or("verus"), &args, ws, opts.timeout, true);
    let parsed: Option<Value> = o.stdout.find('{').and_then(|i| serde_json::from_str(&o.stdout[i..]).ok());
    let res = parsed.as_ref().map(|p| p["verification-results"].clone()).unwrap_or(Value::Null);
    let verified = res["verified"].as_u64().unwrap_or(0);
    let errors = res["errors"].as_u64().unwrap_or(0);
    let vir_err = res["encountered-vir-error"].as_bool().unwrap_or(false);
    // `success` is only reported when the whole crate is verified.
    let success = !res.is_null()
        && errors == 0
        && !vir_err
        && !res["encountered-error"].as_bool().unwrap_or(false)
        && res["success"].as_bool().unwrap_or(true);
    let src = std::fs::read_to_string(ws.join(format!("core/src/{module}.rs"))).unwrap_or_default();
    let messages = parse_errors(&o.stderr, module, &src);
    let failed_fns: BTreeSet<String> = messages.iter().filter_map(|m| m["fn"].as_str().map(|s| s.to_string())).collect();
    let verdict = if o.timed_out {
        "timeout"
    } else if success && o.status == Some(0) {
        "proved"
    } else if errors > 0 && !vir_err {
        "failed"
    } else {
        "error"
    };
    json!({
        "prover": "verus",
        "module": module,
        "verdict": verdict,
        "verified": verified,
        "errors": errors,
        "failedFns": failed_fns,
        "messages": messages,
        "wallMs": o.ms as u64,
        "peakRssMb": o.peak_rss_mb,
        "outOfMemory": o.mem_killed.is_some(),
        "rlimit": opts.rlimit,
        "smtMs": parsed.as_ref().and_then(|p| p["times-ms"]["smt"]["smt-run"].as_u64()),
        "raw": tail(&o.stderr, 6000),
    })
}

/// Error blocks from Verus' stderr, with the line and enclosing function in `module`.
fn parse_errors(stderr: &str, module: &str, src: &str) -> Vec<Value> {
    let fns = fn_ranges(src);
    let mut out = vec![];
    let mut cur: Vec<&str> = vec![];
    let flush = |cur: &mut Vec<&str>, out: &mut Vec<Value>| {
        if cur.is_empty() {
            return;
        }
        let text = cur.join("\n");
        let mut line = None;
        for l in cur.iter() {
            if let Some(rest) = l.trim_start().strip_prefix("--> ") {
                if rest.contains(&format!("{module}.rs")) {
                    line = rest.rsplit(':').nth(1).and_then(|x| x.parse::<usize>().ok());
                    break;
                }
            }
        }
        let f = line.and_then(|ln| fns.iter().find(|(_, a, b)| *a <= ln && ln <= *b).map(|x| x.0.clone()));
        out.push(json!({ "text": clip(&text, 2500), "line": line, "fn": f }));
        cur.clear();
    };
    for l in stderr.lines() {
        if l.starts_with("error") || l.starts_with("warning") || l.starts_with("note:") && cur.is_empty() || l.starts_with("verification results") {
            flush(&mut cur, &mut out);
            if l.starts_with("error") && !l.starts_with("error: aborting") {
                cur.push(l);
            }
        } else if !cur.is_empty() {
            cur.push(l);
        }
    }
    flush(&mut cur, &mut out);
    out.truncate(12);
    out
}

/// (name, first line, last line) of every fn in a Verus module.
fn fn_ranges(src: &str) -> Vec<(String, usize, usize)> {
    let Ok(sp) = split(src) else { return vec![] };
    let mut out = vec![];
    for (_, f) in &sp.blocks {
        for it in &f.items {
            match it {
                verus_syn::Item::Fn(fun) => {
                    let s = verus_syn::spanned::Spanned::span(it);
                    out.push((fun.sig.ident.to_string(), s.start().line, s.end().line));
                }
                verus_syn::Item::Impl(im) => {
                    for ii in &im.items {
                        if let verus_syn::ImplItem::Fn(m) = ii {
                            let s = verus_syn::spanned::Spanned::span(ii);
                            out.push((m.sig.ident.to_string(), s.start().line, s.end().line));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    out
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

// ------------------------------------------------------------------ workspace

pub fn core_cargo() -> String {
    format!(
        r#"[package]
name = "vlab_core"
version = "0.1.0"
edition = "2021"

[dependencies]
vstd = "{VSTD_VERSION}"

[lints.rust]
unexpected_cfgs = {{ level = "warn", check-cfg = ['cfg(kani)', 'cfg(verus_only)', 'cfg(verus_keep_ghost)', 'cfg(verus_keep_ghost_body)'] }}
"#
    )
}

pub const CORE_LIB: &str = "//! Generated by vlab gen (Verus mode). `candidate.rs` is replaced on every attempt.
#![allow(dead_code, unused_imports, unused_variables, unused_mut, unused_parens, non_snake_case, non_upper_case_globals, unused_assignments, unreachable_code, unused_braces)]
pub mod types;
pub mod reference;
pub mod vref;
pub mod best;
pub mod candidate;
";

pub fn types_rs(an: &Analysis) -> String {
    let body: String = an.types_rs.lines().filter(|l| !l.starts_with("//!")).collect::<Vec<_>>().join("\n");
    format!("//! Frozen types: every item a `pub fn` signature depends on. Shared by all versions.\nuse vstd::prelude::*;\nverus! {{\n{body}\n}} // verus!\n")
}
