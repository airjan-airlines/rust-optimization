//! syn-based contract checker (SPEC section 3) and the shared body rules used by the
//! guardrails (section 6.3). Rules are an allowlist: anything not recognized is rejected.
use crate::model::*;
use proc_macro2::Span;
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{Expr, FnArg, Item, Pat, ReturnType, Type};

pub fn line_of(s: Span) -> usize {
    s.start().line
}

pub fn toks<T: ToTokens>(t: &T) -> String {
    t.to_token_stream().to_string()
}

const PRIM_TYPES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool",
];
const PRELUDE_OK: &[&str] =
    &["Option", "Some", "None", "Result", "Ok", "Err", "Self", "Default", "From", "Into", "TryFrom", "TryInto"];
const STD_MODULES_OK: &[&str] = &[
    "cmp", "num", "ops", "convert", "hint", "mem", "iter", "option", "result", "primitive", "array", "slice",
    "marker", "default", "clone", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128",
    "isize", "bool",
];
const MACROS_OK: &[&str] = &[
    "assert", "assert_eq", "assert_ne", "debug_assert", "debug_assert_eq", "debug_assert_ne", "panic", "unreachable",
    "matches",
];
const DERIVES_OK: &[&str] = &["Clone", "Copy", "Debug", "PartialEq", "Eq", "Hash", "PartialOrd", "Ord", "Default"];
const ATTRS_OK: &[&str] = &["doc", "derive", "inline", "allow", "must_use", "rustfmt", "cold"];

fn banned_ident(name: &str) -> Option<(&'static str, &'static str)> {
    Some(match name {
        "f32" | "f64" => ("float", "floating point is not supported in v1"),
        "Vec" | "String" | "Box" | "Rc" | "Arc" | "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet" | "VecDeque"
        | "BinaryHeap" | "LinkedList" | "str" => ("heap-type", "heap-allocated types are not allowed"),
        "Cell" | "RefCell" | "UnsafeCell" | "OnceCell" | "Mutex" | "RwLock" => {
            ("interior-mut", "interior mutability is not allowed")
        }
        _ => return None,
    })
}

fn std_module_rule(m: &str) -> (&'static str, &'static str) {
    match m {
        "arch" | "simd" => ("simd", "std::arch / SIMD intrinsics are not allowed"),
        "io" | "fs" | "net" | "process" | "env" | "thread" | "os" | "ffi" | "time" | "fmt" => {
            ("io", "I/O, OS and environment access is not allowed")
        }
        "cell" | "sync" => ("interior-mut", "interior mutability is not allowed"),
        "ptr" | "alloc" | "boxed" | "vec" | "string" | "collections" | "rc" | "intrinsics" => {
            ("heap-or-unsafe", "pointers, allocation and intrinsics are not allowed")
        }
        _ => ("disallowed-path", "this std module is not on the allowlist"),
    }
}

/// Which names a path may start with.
pub struct Scope {
    pub locals: BTreeSet<String>,
}

pub struct Rules<'a> {
    pub scope: &'a Scope,
    pub v: Vec<Violation>,
}

impl<'a> Rules<'a> {
    pub fn new(scope: &'a Scope) -> Self {
        Rules { scope, v: vec![] }
    }
    fn push(&mut self, rule: &str, span: Span, msg: impl Into<String>) {
        self.v.push(Violation::new(rule, line_of(span), msg));
    }

    fn check_segments(&mut self, segs: &[String], leading_colon: bool, span: Span) {
        let full = segs.join("::");
        if segs.is_empty() {
            return;
        }
        let root = segs[0].as_str();
        if segs.iter().any(|s| s == "reference" || s == "best") {
            self.push("reference-call", span, format!("`{full}`: calling the reference (or best) version is not allowed"));
            return;
        }
        if segs.len() == 1 && !leading_colon {
            if let Some((rule, msg)) = banned_ident(root) {
                self.push(rule, span, format!("`{root}`: {msg}"));
            }
            return;
        }
        match root {
            "core" | "std" => {
                let m = segs.get(1).map(|s| s.as_str()).unwrap_or("");
                if !STD_MODULES_OK.contains(&m) {
                    let (rule, msg) = std_module_rule(m);
                    self.push(rule, span, format!("`{full}`: {msg}"));
                } else if let Some(last) = segs.last() {
                    if let Some((rule, msg)) = banned_ident(last) {
                        self.push(rule, span, format!("`{full}`: {msg}"));
                    }
                }
            }
            "crate" | "super" => {
                if segs.get(1).map(|s| s.as_str()) != Some("types") {
                    self.push("disallowed-path", span, format!("`{full}`: only `crate::types` may be referenced"));
                }
            }
            "self" => {}
            _ if leading_colon => {
                self.push("external-crate", span, format!("`{full}`: external crates are not allowed"));
            }
            _ if self.scope.locals.contains(root) || PRIM_TYPES.contains(&root) || PRELUDE_OK.contains(&root) => {}
            _ => {
                self.push("external-crate", span, format!("`{full}`: `{root}` is not a local item, primitive or allowed std path"));
            }
        }
    }

    fn check_use(&mut self, tree: &syn::UseTree, prefix: &mut Vec<String>, span: Span) {
        use syn::UseTree::*;
        match tree {
            Path(p) => {
                prefix.push(p.ident.to_string());
                self.check_use(&p.tree, prefix, span);
                prefix.pop();
            }
            Name(n) => {
                prefix.push(n.ident.to_string());
                self.check_use_path(prefix, span);
                prefix.pop();
            }
            Rename(r) => {
                prefix.push(r.ident.to_string());
                self.check_use_path(prefix, span);
                prefix.pop();
            }
            Glob(_) => {
                prefix.push("*".into());
                self.check_use_path(prefix, span);
                prefix.pop();
            }
            Group(g) => {
                for t in &g.items {
                    self.check_use(t, prefix, span);
                }
            }
        }
    }

    fn check_use_path(&mut self, segs: &[String], span: Span) {
        let segs: Vec<String> = segs.iter().filter(|s| *s != "*").cloned().collect();
        if segs.len() <= 1 {
            // `use Foo::*` with a local enum, etc.
            if let Some(r) = segs.first() {
                if !(self.scope.locals.contains(r) || PRELUDE_OK.contains(&r.as_str())) {
                    self.push("external-crate", span, format!("`use {r}`: external crates are not allowed"));
                }
            }
            return;
        }
        self.check_segments(&segs, false, span);
    }

    fn check_macro(&mut self, m: &syn::Macro) {
        let name = m.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
        let span = m.path.span();
        if !MACROS_OK.contains(&name.as_str()) || m.path.segments.len() > 1 {
            let rule = match name.as_str() {
                "println" | "print" | "eprintln" | "eprint" | "write" | "writeln" | "dbg" | "format" | "include"
                | "include_str" | "include_bytes" | "env" | "option_env" | "file" | "format_args" => "io",
                "cfg" => "cfg",
                "asm" | "global_asm" | "naked_asm" => "unsafe",
                "vec" => "heap-type",
                _ => "macro",
            };
            self.push(rule, span, format!("`{name}!` is not allowed"));
            return;
        }
        // Allowed macro: still check what is inside it.
        if name == "matches" {
            let parser = |input: syn::parse::ParseStream| -> syn::Result<Expr> {
                let e: Expr = input.parse()?;
                let _: proc_macro2::TokenStream = input.parse()?;
                Ok(e)
            };
            match syn::parse::Parser::parse2(parser, m.tokens.clone()) {
                Ok(e) => self.visit_expr(&e),
                Err(_) => self.push("macro", span, "could not parse `matches!` arguments"),
            }
            return;
        }
        match m.parse_body_with(syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated) {
            Ok(args) => {
                for e in &args {
                    self.visit_expr(e);
                }
            }
            Err(_) => self.push("macro", span, format!("could not parse `{name}!` arguments")),
        }
    }
}

impl<'a, 'ast> Visit<'ast> for Rules<'a> {
    fn visit_item(&mut self, i: &'ast Item) {
        let span = i.span();
        match i {
            Item::Fn(_) | Item::Const(_) | Item::Struct(_) | Item::Enum(_) | Item::Use(_) | Item::Type(_) => {}
            Item::Static(s) => {
                if !matches!(s.mutability, syn::StaticMutability::None) {
                    self.push("static-mut", span, "`static mut` is not allowed");
                }
            }
            Item::ExternCrate(_) => self.push("external-crate", span, "`extern crate` is not allowed"),
            Item::ForeignMod(_) => self.push("unsafe", span, "`extern` blocks are not allowed"),
            Item::Impl(_) => self.push("item", span, "`impl` blocks are not allowed in v1; use free functions"),
            Item::Trait(_) | Item::TraitAlias(_) => self.push("item", span, "traits are not allowed in v1"),
            Item::Mod(_) => self.push("item", span, "modules are not allowed; paste a single flat file"),
            Item::Macro(_) => self.push("macro", span, "macro definitions are not allowed"),
            Item::Union(_) => self.push("unsafe", span, "unions are not allowed"),
            _ => self.push("item", span, "unsupported item"),
        }
        visit::visit_item(self, i);
    }
    fn visit_item_use(&mut self, u: &'ast syn::ItemUse) {
        for a in &u.attrs {
            self.visit_attribute(a);
        }
        self.check_use(&u.tree, &mut vec![], u.span());
    }
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        let s = &f.sig;
        if s.unsafety.is_some() {
            self.push("unsafe", s.span(), "`unsafe fn` is not allowed");
        }
        if s.asyncness.is_some() {
            self.push("async", s.span(), "`async fn` is not allowed");
        }
        if s.abi.is_some() {
            self.push("unsafe", s.span(), "`extern` functions are not allowed");
        }
        visit::visit_item_fn(self, f);
    }
    fn visit_attribute(&mut self, a: &'ast syn::Attribute) {
        let name = a.path().segments.first().map(|s| s.ident.to_string()).unwrap_or_default();
        if name == "cfg" || name == "cfg_attr" {
            self.push("cfg", a.span(), "`#[cfg]` / `#[cfg_attr]` are not allowed (the candidate must not detect verification)");
            return;
        }
        if !ATTRS_OK.contains(&name.as_str()) {
            self.push("attribute", a.span(), format!("attribute `#[{name}]` is not allowed"));
            return;
        }
        if name == "derive" {
            let _ = a.parse_nested_meta(|m| {
                let d = m.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
                if !DERIVES_OK.contains(&d.as_str()) {
                    self.push("attribute", a.span(), format!("`derive({d})` is not allowed"));
                }
                Ok(())
            });
        }
    }
    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        self.check_macro(m);
    }
    fn visit_path(&mut self, p: &'ast syn::Path) {
        let segs: Vec<String> = p.segments.iter().map(|s| s.ident.to_string()).collect();
        self.check_segments(&segs, p.leading_colon.is_some(), p.span());
        visit::visit_path(self, p);
    }
    fn visit_expr_unsafe(&mut self, e: &'ast syn::ExprUnsafe) {
        self.push("unsafe", e.span(), "`unsafe` blocks are not allowed");
    }
    fn visit_expr_async(&mut self, e: &'ast syn::ExprAsync) {
        self.push("async", e.span(), "`async` is not allowed");
    }
    fn visit_expr_await(&mut self, e: &'ast syn::ExprAwait) {
        self.push("async", e.span(), "`.await` is not allowed");
    }
    fn visit_lit(&mut self, l: &'ast syn::Lit) {
        if let syn::Lit::Float(f) = l {
            self.push("float", f.span(), "floating point literals are not allowed");
        }
        if let syn::Lit::Str(_) | syn::Lit::ByteStr(_) = l {
            // Strings only make sense as panic messages; allowed.
        }
    }
    fn visit_type_bare_fn(&mut self, t: &'ast syn::TypeBareFn) {
        if t.unsafety.is_some() || t.abi.is_some() {
            self.push("unsafe", t.span(), "unsafe / extern fn pointer types are not allowed");
        }
        visit::visit_type_bare_fn(self, t);
    }
    fn visit_type_ptr(&mut self, t: &'ast syn::TypePtr) {
        self.push("heap-or-unsafe", t.span(), "raw pointers are not allowed");
    }
    fn visit_type_trait_object(&mut self, t: &'ast syn::TypeTraitObject) {
        self.push("param-type", t.span(), "trait objects are not allowed");
    }
}

// ---------------------------------------------------------------- recursion

struct Calls<'a> {
    fns: &'a BTreeSet<String>,
    out: BTreeSet<String>,
}
impl<'a, 'ast> Visit<'ast> for Calls<'a> {
    fn visit_expr_path(&mut self, e: &'ast syn::ExprPath) {
        let segs: Vec<String> = e.path.segments.iter().map(|s| s.ident.to_string()).collect();
        let name = match segs.as_slice() {
            [n] => Some(n.clone()),
            [s, n] if s == "self" => Some(n.clone()),
            _ => None,
        };
        if let Some(n) = name {
            if self.fns.contains(&n) {
                self.out.insert(n);
            }
        }
        visit::visit_expr_path(self, e);
    }
}

struct FnCollector<'ast> {
    fns: Vec<&'ast syn::ItemFn>,
}
impl<'ast> Visit<'ast> for FnCollector<'ast> {
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        self.fns.push(f);
        visit::visit_item_fn(self, f);
    }
}

/// Any cycle in the local call graph (direct or mutual recursion), including fn pointers.
pub fn check_recursion(file: &syn::File) -> Vec<Violation> {
    let mut col = FnCollector { fns: vec![] };
    col.visit_file(file);
    let names: BTreeSet<String> = col.fns.iter().map(|f| f.sig.ident.to_string()).collect();
    let mut graph: BTreeMap<String, (BTreeSet<String>, usize)> = BTreeMap::new();
    for f in &col.fns {
        let mut c = Calls { fns: &names, out: BTreeSet::new() };
        c.visit_block(&f.block);
        graph.insert(f.sig.ident.to_string(), (c.out, line_of(f.sig.ident.span())));
    }
    // DFS cycle detection.
    let mut state: HashMap<String, u8> = HashMap::new(); // 1 = on stack, 2 = done
    let mut out = vec![];
    fn dfs(
        n: &str,
        g: &BTreeMap<String, (BTreeSet<String>, usize)>,
        st: &mut HashMap<String, u8>,
        path: &mut Vec<String>,
        out: &mut Vec<Violation>,
    ) {
        st.insert(n.to_string(), 1);
        path.push(n.to_string());
        if let Some((callees, _)) = g.get(n) {
            for c in callees {
                match st.get(c.as_str()).copied() {
                    Some(1) => {
                        let start = path.iter().position(|p| p == c).unwrap_or(0);
                        let mut cyc = path[start..].to_vec();
                        cyc.push(c.clone());
                        let line = g.get(c.as_str()).map(|x| x.1).unwrap_or(0);
                        out.push(Violation::new("recursion", line, format!("recursion is not allowed: {}", cyc.join(" -> "))));
                    }
                    Some(_) => {}
                    None => dfs(c, g, st, path, out),
                }
            }
        }
        path.pop();
        st.insert(n.to_string(), 2);
    }
    let keys: Vec<String> = graph.keys().cloned().collect();
    for k in keys {
        if !state.contains_key(&k) {
            dfs(&k, &graph, &mut state, &mut vec![], &mut out);
        }
    }
    out
}

// ---------------------------------------------------------------- signatures

pub fn item_name(i: &Item) -> Option<String> {
    Some(match i {
        Item::Fn(f) => f.sig.ident.to_string(),
        Item::Const(c) => c.ident.to_string(),
        Item::Static(s) => s.ident.to_string(),
        Item::Struct(s) => s.ident.to_string(),
        Item::Enum(e) => e.ident.to_string(),
        Item::Type(t) => t.ident.to_string(),
        Item::Union(u) => u.ident.to_string(),
        _ => return None,
    })
}

fn is_pub(v: &syn::Visibility) -> bool {
    !matches!(v, syn::Visibility::Inherited)
}

pub fn item_vis(i: &Item) -> Option<&syn::Visibility> {
    Some(match i {
        Item::Fn(f) => &f.vis,
        Item::Const(c) => &c.vis,
        Item::Static(s) => &s.vis,
        Item::Struct(s) => &s.vis,
        Item::Enum(e) => &e.vis,
        Item::Type(t) => &t.vis,
        Item::Use(u) => &u.vis,
        _ => return None,
    })
}

/// Literal integer consts, for array lengths like `[u8; N]`.
fn const_values(file: &syn::File) -> HashMap<String, usize> {
    let mut m = HashMap::new();
    for it in &file.items {
        if let Item::Const(c) = it {
            if let Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(i), .. }) = &*c.expr {
                if let Ok(v) = i.base10_parse::<usize>() {
                    m.insert(c.ident.to_string(), v);
                }
            }
        }
    }
    m
}

fn eval_len(e: &Expr, consts: &HashMap<String, usize>) -> Result<usize, String> {
    match e {
        Expr::Lit(syn::ExprLit { lit: syn::Lit::Int(i), .. }) => i.base10_parse::<usize>().map_err(|e| e.to_string()),
        Expr::Path(p) if p.path.segments.len() == 1 => {
            let n = p.path.segments[0].ident.to_string();
            consts.get(&n).copied().ok_or_else(|| format!("array length `{n}` must be a literal or a local const with a literal value"))
        }
        Expr::Paren(p) => eval_len(&p.expr, consts),
        _ => Err(format!("array length `{}` must be a literal or a local const", toks(e))),
    }
}

fn value_ty(t: &Type, consts: &HashMap<String, usize>) -> Result<Ty, (&'static str, String)> {
    match t {
        Type::Paren(p) => value_ty(&p.elem, consts),
        Type::Group(g) => value_ty(&g.elem, consts),
        Type::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 && p.path.segments[0].arguments.is_none() => {
            let n = p.path.segments[0].ident.to_string();
            if n == "bool" {
                Ok(Ty::Bool)
            } else if INT_NAMES.contains(&n.as_str()) {
                Ok(Ty::Int { name: n })
            } else if n == "f32" || n == "f64" {
                Err(("float-param", format!("`{n}` parameters are not supported in v1")))
            } else if n == "char" {
                Err(("param-type", "`char` parameters are not supported in v1".into()))
            } else if banned_ident(&n).is_some() {
                Err(("heap-param", format!("`{n}` parameters are not allowed (no heap types)")))
            } else {
                Err(("param-type", format!("parameter type `{n}` is not supported; use integers, bool, arrays, slices or tuples")))
            }
        }
        Type::Path(p) => {
            let n = p.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
            if banned_ident(&n).is_some() {
                Err(("heap-param", format!("`{}` parameters are not allowed (no heap types)", toks(t))))
            } else {
                Err(("param-type", format!("parameter type `{}` is not supported", toks(t))))
            }
        }
        Type::Array(a) => {
            let len = eval_len(&a.len, consts).map_err(|m| ("array-len", m))?;
            if len > MAX_LEN {
                return Err(("array-len", format!("array length {len} exceeds the maximum of {MAX_LEN}")));
            }
            Ok(Ty::Array { elem: Box::new(value_ty(&a.elem, consts)?), len })
        }
        Type::Tuple(tu) if !tu.elems.is_empty() => {
            let elems = tu.elems.iter().map(|e| value_ty(e, consts)).collect::<Result<Vec<_>, _>>()?;
            if elems.len() > 8 {
                return Err(("param-type", "tuples have at most 8 fields".into()));
            }
            Ok(Ty::Tuple { elems })
        }
        Type::Reference(_) => Err(("param-type", format!("`{}`: references are only allowed as `&[T]`, `&mut [T]`, `&[T; N]` or `&mut [T; N]`", toks(t)))),
        _ => Err(("param-type", format!("parameter type `{}` is not supported", toks(t)))),
    }
}

fn param_kind(t: &Type, consts: &HashMap<String, usize>) -> Result<ParamKind, (&'static str, String)> {
    if let Type::Reference(r) = t {
        if r.lifetime.is_some() {
            return Err(("generics", "explicit lifetimes are not allowed in entry signatures".into()));
        }
        let m = r.mutability.is_some();
        return match &*r.elem {
            Type::Slice(s) => {
                let elem = value_ty(&s.elem, consts)?;
                Ok(if m { ParamKind::MutSlice { elem, bound: 0 } } else { ParamKind::Slice { elem, bound: 0 } })
            }
            Type::Array(_) => match value_ty(&r.elem, consts)? {
                Ty::Array { elem, len } => Ok(if m { ParamKind::MutArray { elem: *elem, len } } else { ParamKind::RefArray { elem: *elem, len } }),
                _ => unreachable!(),
            },
            _ => Err(("param-type", format!("`{}`: references are only allowed to slices or arrays", toks(t)))),
        };
    }
    Ok(ParamKind::Value { ty: value_ty(t, consts)? })
}

struct RetCheck<'a> {
    local_types: &'a BTreeSet<String>,
    used_local: BTreeSet<String>,
    v: Vec<Violation>,
}
impl<'a> RetCheck<'a> {
    fn check(&mut self, t: &Type) {
        let line = line_of(t.span());
        match t {
            Type::Paren(p) => self.check(&p.elem),
            Type::Tuple(tu) => tu.elems.iter().for_each(|e| self.check(e)),
            Type::Array(a) => self.check(&a.elem),
            Type::Reference(_) => self.v.push(Violation::new("return-type", line, "returning references is not allowed; return owned values")),
            Type::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                let seg = &p.path.segments[0];
                let n = seg.ident.to_string();
                if PRIM_TYPES.contains(&n.as_str()) {
                } else if n == "Option" || n == "Result" {
                    if let syn::PathArguments::AngleBracketed(a) = &seg.arguments {
                        for g in &a.args {
                            if let syn::GenericArgument::Type(t) = g {
                                self.check(t);
                            }
                        }
                    }
                } else if self.local_types.contains(&n) {
                    self.used_local.insert(n);
                } else if n == "f32" || n == "f64" {
                    self.v.push(Violation::new("float", line, "floating point return values are not supported in v1"));
                } else {
                    self.v.push(Violation::new("return-type", line, format!("return type `{n}` is not allowed (heap types and external types are not supported)")));
                }
            }
            _ => self.v.push(Violation::new("return-type", line, format!("return type `{}` is not supported", toks(t)))),
        }
    }
}

/// Idents referenced from types / exprs, to compute the frozen closure.
pub struct Idents {
    pub out: BTreeSet<String>,
}
impl<'ast> Visit<'ast> for Idents {
    fn visit_path(&mut self, p: &'ast syn::Path) {
        if let Some(s) = p.segments.first() {
            self.out.insert(s.ident.to_string());
        }
        visit::visit_path(self, p);
    }
}

pub struct Annot {
    pub bounds: BTreeMap<String, usize>,
    pub requires: Vec<String>,
    pub unwind: Option<u32>,
    pub benches: Vec<BenchInput>,
}

fn parse_annotations(f: &syn::ItemFn, rules: &mut Rules, v: &mut Vec<Violation>) -> Annot {
    let mut a = Annot { bounds: BTreeMap::new(), requires: vec![], unwind: None, benches: vec![] };
    for attr in &f.attrs {
        if !attr.path().is_ident("doc") {
            continue;
        }
        let syn::Meta::NameValue(nv) = &attr.meta else { continue };
        let Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) = &nv.value else { continue };
        let text = s.value();
        let text = text.trim();
        if !text.starts_with('@') {
            continue;
        }
        let line = line_of(attr.span());
        let (kw, rest) = match text.find(char::is_whitespace) {
            Some(i) => (&text[..i], text[i..].trim()),
            None => (text, ""),
        };
        match kw {
            "@bound" => {
                let parts: Vec<&str> = rest.split_whitespace().collect();
                match parts.as_slice() {
                    [p, n] => match n.parse::<usize>() {
                        Ok(n) if n <= MAX_LEN => {
                            a.bounds.insert(p.to_string(), n);
                        }
                        Ok(n) => v.push(Violation::new("bound-too-large", line, format!("@bound {p} {n}: the maximum is {MAX_LEN}"))),
                        Err(_) => v.push(Violation::new("annotation", line, format!("@bound expects `<param> <N>`, got `{rest}`"))),
                    },
                    _ => v.push(Violation::new("annotation", line, format!("@bound expects `<param> <N>`, got `{rest}`"))),
                }
            }
            "@requires" => match syn::parse_str::<Expr>(rest) {
                Ok(e) => {
                    let before = rules.v.len();
                    rules.visit_expr(&e);
                    for x in rules.v.iter_mut().skip(before) {
                        x.line = line;
                    }
                    a.requires.push(rest.to_string());
                }
                Err(e) => v.push(Violation::new("annotation", line, format!("@requires is not a valid Rust expression: {e}"))),
            },
            "@unwind" => match rest.parse::<u32>() {
                Ok(n) if n >= 1 && n <= 10_000 => a.unwind = Some(n),
                _ => v.push(Violation::new("annotation", line, format!("@unwind expects a positive integer, got `{rest}`"))),
            },
            "@bench" => {
                let (name, expr) = match rest.find(char::is_whitespace) {
                    Some(i) => (&rest[..i], rest[i..].trim()),
                    None => (rest, ""),
                };
                match syn::parse_str::<Expr>(expr) {
                    Ok(e) if !name.is_empty() => {
                        let before = rules.v.len();
                        rules.visit_expr(&e);
                        for x in rules.v.iter_mut().skip(before) {
                            x.line = line;
                        }
                        a.benches.push(BenchInput { name: name.to_string(), expr: expr.to_string() });
                    }
                    _ => v.push(Violation::new("annotation", line, format!("@bench expects `<name> <rust expr>`, got `{rest}`"))),
                }
            }
            other => v.push(Violation::new("annotation", line, format!("unknown annotation `{other}`"))),
        }
    }
    a
}

/// Solver-hostile operations, for timeout explanations.
struct SlowOps {
    hints: BTreeSet<String>,
}
impl<'ast> Visit<'ast> for SlowOps {
    fn visit_expr_binary(&mut self, b: &'ast syn::ExprBinary) {
        use syn::BinOp::*;
        let lit = |e: &Expr| matches!(e, Expr::Lit(_));
        match b.op {
            Div(_) | Rem(_) | DivAssign(_) | RemAssign(_) => {
                if !lit(&b.right) {
                    self.hints.insert("division by a non-constant".into());
                } else {
                    self.hints.insert("division".into());
                }
            }
            Mul(_) | MulAssign(_) if !lit(&b.left) && !lit(&b.right) => {
                self.hints.insert("non-constant multiplication".into());
            }
            _ => {}
        }
        visit::visit_expr_binary(self, b);
    }
    fn visit_expr_method_call(&mut self, m: &'ast syn::ExprMethodCall) {
        let n = m.method.to_string();
        if n.contains("div") || n.contains("rem") {
            self.hints.insert("division".into());
        }
        if n.contains("mul") {
            self.hints.insert("multiplication".into());
        }
        visit::visit_expr_method_call(self, m);
    }
    fn visit_type_path(&mut self, p: &'ast syn::TypePath) {
        if p.path.is_ident("u128") || p.path.is_ident("i128") {
            self.hints.insert("128-bit integers".into());
        }
        visit::visit_type_path(self, p);
    }
}

pub fn slow_hints(file: &syn::File) -> Vec<String> {
    let mut s = SlowOps { hints: BTreeSet::new() };
    s.visit_file(file);
    s.hints.into_iter().collect()
}

/// Strip visibility and docs, to compare a candidate's copy of a frozen type with the original.
pub fn normalize_item(i: &Item) -> String {
    let mut i = i.clone();
    fn strip(attrs: &mut Vec<syn::Attribute>) {
        attrs.retain(|a| !a.path().is_ident("doc"));
    }
    match &mut i {
        Item::Struct(s) => {
            s.vis = syn::Visibility::Inherited;
            strip(&mut s.attrs);
            for f in s.fields.iter_mut() {
                f.vis = syn::Visibility::Inherited;
                strip(&mut f.attrs);
            }
        }
        Item::Enum(e) => {
            e.vis = syn::Visibility::Inherited;
            strip(&mut e.attrs);
            for v in e.variants.iter_mut() {
                strip(&mut v.attrs);
            }
        }
        Item::Const(c) => {
            c.vis = syn::Visibility::Inherited;
            strip(&mut c.attrs);
        }
        Item::Type(t) => {
            t.vis = syn::Visibility::Inherited;
            strip(&mut t.attrs);
        }
        _ => {}
    }
    // Pretty-print so formatting (trailing commas, spacing) does not count as a change.
    prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items: vec![i] })
}

fn make_pub(i: &Item) -> Item {
    let mut i = i.clone();
    let public: syn::Visibility = syn::parse_quote!(pub);
    match &mut i {
        Item::Struct(s) => {
            s.vis = public.clone();
            for f in s.fields.iter_mut() {
                f.vis = public.clone();
            }
        }
        Item::Enum(e) => e.vis = public,
        Item::Const(c) => c.vis = public,
        Item::Type(t) => t.vis = public,
        _ => {}
    }
    i
}

// ---------------------------------------------------------------- source surgery

/// Byte offsets of each line start, for span -> offset conversion.
pub struct LineMap<'a> {
    src: &'a str,
    starts: Vec<usize>,
}
impl<'a> LineMap<'a> {
    pub fn new(src: &'a str) -> Self {
        let mut starts = vec![0];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push(i + 1);
            }
        }
        LineMap { src, starts }
    }
    /// proc-macro2 columns count chars.
    pub fn offset(&self, lc: proc_macro2::LineColumn) -> usize {
        let start = self.starts.get(lc.line.saturating_sub(1)).copied().unwrap_or(self.src.len());
        self.src[start..].char_indices().nth(lc.column).map(|(i, _)| start + i).unwrap_or(self.src.len())
    }
}

/// Replace the given spans with spaces (newlines kept), so line numbers stay put.
pub fn blank_spans(src: &str, spans: &[Span]) -> String {
    let lm = LineMap::new(src);
    let mut bytes: Vec<u8> = src.as_bytes().to_vec();
    for s in spans {
        let a = lm.offset(s.start());
        let b = lm.offset(s.end());
        for x in bytes.iter_mut().take(b).skip(a) {
            if *x != b'\n' {
                *x = b' ';
            }
        }
    }
    // Spaces replace whole UTF-8 sequences byte by byte, so the result is still valid UTF-8.
    String::from_utf8(bytes).unwrap_or_else(|_| src.to_string())
}

/// Blank out inner (`//!`, `#![..]`) attributes at file level.
pub fn inner_attr_spans(file: &syn::File) -> Vec<Span> {
    file.attrs.iter().map(|a| a.span()).collect()
}

/// Header prepended onto line 1 (no newline) so diagnostics keep the original line numbers.
pub const MODULE_HEADER: &str = "use crate::types::*; ";

// ---------------------------------------------------------------- check

pub struct CheckResult {
    pub violations: Vec<Violation>,
    pub analysis: Option<Analysis>,
}

pub fn check_paste(src: &str) -> CheckResult {
    let mut v: Vec<Violation> = vec![];
    let nlines = src.lines().count();
    if nlines > MAX_LINES {
        v.push(Violation::new("max-lines", MAX_LINES + 1, format!("the paste has {nlines} lines; the maximum is {MAX_LINES}")));
    }
    let file = match syn::parse_file(src) {
        Ok(f) => f,
        Err(e) => {
            v.push(Violation::new("parse-error", line_of(e.span()), e.to_string()));
            return CheckResult { violations: v, analysis: None };
        }
    };
    for a in &file.attrs {
        if !a.path().is_ident("doc") {
            v.push(Violation::new("attribute", line_of(a.span()), "inner attributes (`#![...]`) are not allowed"));
        }
    }

    let locals: BTreeSet<String> = file.items.iter().filter_map(item_name).collect();
    // Enum variants brought in with `use Enum::*` are reached through the enum name.
    let scope = Scope { locals: locals.clone() };
    let mut rules = Rules::new(&scope);
    for it in &file.items {
        rules.visit_item(it);
    }
    v.extend(check_recursion(&file));

    let consts = const_values(&file);
    let local_types: BTreeSet<String> = file
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Struct(s) => Some(s.ident.to_string()),
            Item::Enum(e) => Some(e.ident.to_string()),
            Item::Type(t) => Some(t.ident.to_string()),
            _ => None,
        })
        .collect();

    let pub_fns: Vec<&syn::ItemFn> = file
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Fn(f) if is_pub(&f.vis) => Some(f),
            _ => None,
        })
        .collect();
    if pub_fns.is_empty() {
        v.push(Violation::new("pub-fn-count", 1, "no `pub fn` entry points found; mark the functions to optimize `pub`"));
    }
    if pub_fns.len() > MAX_PUB_FNS {
        v.push(Violation::new("pub-fn-count", line_of(pub_fns[MAX_PUB_FNS].sig.ident.span()), format!("{} `pub fn`s; the maximum is {MAX_PUB_FNS}", pub_fns.len())));
    }
    for it in &file.items {
        if let Some(vis) = item_vis(it) {
            if !matches!(vis, syn::Visibility::Inherited | syn::Visibility::Public(_)) {
                v.push(Violation::new("visibility", line_of(it.span()), "use plain `pub` or private items"));
            }
        }
    }

    let hints = slow_hints(&file);
    let mut entries = vec![];
    let mut sig_idents = BTreeSet::new();
    let mut ret_locals = BTreeSet::new();
    for f in &pub_fns {
        let fline = line_of(f.sig.ident.span());
        let name = f.sig.ident.to_string();
        if !f.sig.generics.params.is_empty() || f.sig.generics.where_clause.is_some() {
            v.push(Violation::new("generics", fline, format!("`{name}`: generic entry points are not allowed")));
        }
        if f.sig.variadic.is_some() {
            v.push(Violation::new("param-type", fline, "variadic functions are not allowed"));
        }
        let ann = parse_annotations(f, &mut rules, &mut v);
        let mut params = vec![];
        for arg in &f.sig.inputs {
            match arg {
                FnArg::Receiver(r) => v.push(Violation::new("param-type", line_of(r.span()), "methods (`self`) are not allowed")),
                FnArg::Typed(pt) => {
                    let pline = line_of(pt.span());
                    let pname = match &*pt.pat {
                        Pat::Ident(pi) if pi.by_ref.is_none() && pi.subpat.is_none() => pi.ident.to_string(),
                        _ => {
                            v.push(Violation::new("param-type", pline, "parameters must be plain names (no patterns)"));
                            continue;
                        }
                    };
                    let mut idents = Idents { out: BTreeSet::new() };
                    idents.visit_type(&pt.ty);
                    sig_idents.extend(idents.out);
                    match param_kind(&pt.ty, &consts) {
                        Ok(mut kind) => {
                            match &mut kind {
                                ParamKind::Slice { bound, .. } | ParamKind::MutSlice { bound, .. } => match ann.bounds.get(&pname) {
                                    Some(b) => *bound = *b,
                                    None => v.push(Violation::new("missing-bound", pline, format!("slice parameter `{pname}` needs a `/// @bound {pname} <N>` annotation"))),
                                },
                                _ => {
                                    if ann.bounds.contains_key(&pname) {
                                        v.push(Violation::new("annotation", fline, format!("@bound {pname}: only slice parameters take a bound")));
                                    }
                                }
                            }
                            params.push(Param { name: pname, kind, ty_src: toks(&pt.ty) });
                        }
                        Err((rule, msg)) => v.push(Violation::new(rule, pline, format!("`{pname}`: {msg}"))),
                    }
                }
            }
        }
        for b in ann.bounds.keys() {
            if !params.iter().any(|p| &p.name == b) && !f.sig.inputs.iter().any(|a| matches!(a, FnArg::Typed(pt) if toks(&pt.pat) == *b)) {
                v.push(Violation::new("annotation", fline, format!("@bound names unknown parameter `{b}`")));
            }
        }
        let ret_src = match &f.sig.output {
            ReturnType::Default => "()".to_string(),
            ReturnType::Type(_, t) => {
                let mut rc = RetCheck { local_types: &local_types, used_local: BTreeSet::new(), v: vec![] };
                rc.check(t);
                v.extend(rc.v);
                ret_locals.extend(rc.used_local);
                let mut idents = Idents { out: BTreeSet::new() };
                idents.visit_type(t);
                sig_idents.extend(idents.out);
                toks(t)
            }
        };
        // Default unwind: largest slice bound / array length + 2, or 66 with no slices.
        let max_slice = params.iter().filter_map(|p| match &p.kind {
            ParamKind::Slice { bound, .. } | ParamKind::MutSlice { bound, .. } => Some(*bound),
            _ => None,
        }).max();
        let max_arr = params.iter().filter_map(|p| match &p.kind {
            ParamKind::RefArray { len, .. } | ParamKind::MutArray { len, .. } => Some(*len),
            ParamKind::Value { ty: Ty::Array { len, .. } } => Some(*len),
            _ => None,
        }).max().unwrap_or(0);
        let unwind = ann.unwind.unwrap_or(match max_slice {
            Some(b) => (b.max(max_arr) + 2) as u32,
            None => 66,
        });
        let mut sig = f.sig.clone();
        sig.inputs.iter_mut().for_each(|a| {
            if let FnArg::Typed(pt) = a {
                if let Pat::Ident(pi) = &mut *pt.pat {
                    pi.mutability = None;
                }
            }
        });
        let signature = format!("pub {}", prettyplease::unparse(&syn::File {
            shebang: None,
            attrs: vec![],
            items: vec![syn::parse_quote!(#sig {})],
        }).trim().trim_end_matches("{}").trim());
        let mut entry_hints = hints.clone();
        if params.iter().any(|p| match &p.kind {
            ParamKind::Value { ty } => ty.is_wide(),
            ParamKind::RefArray { elem, .. } | ParamKind::Slice { elem, .. } | ParamKind::MutSlice { elem, .. } | ParamKind::MutArray { elem, .. } => elem.is_wide(),
        }) && !entry_hints.iter().any(|h| h.contains("128")) {
            entry_hints.push("128-bit integers".into());
        }
        entries.push(Entry {
            name,
            signature,
            bounds: ann.bounds,
            requires: ann.requires,
            unwind,
            params,
            ret_src,
            benches: ann.benches,
            line: fline,
            slow_hints: entry_hints,
        });
    }
    v.extend(rules.v);

    // Frozen closure: local items reachable from signatures.
    let by_name: HashMap<String, &Item> = file.items.iter().filter_map(|i| item_name(i).map(|n| (n, i))).collect();
    let mut frozen: BTreeSet<String> = BTreeSet::new();
    let mut work: Vec<String> = sig_idents.into_iter().filter(|n| by_name.contains_key(n)).collect();
    while let Some(n) = work.pop() {
        if !frozen.insert(n.clone()) {
            continue;
        }
        let it = by_name[&n];
        match it {
            Item::Struct(_) | Item::Enum(_) | Item::Type(_) | Item::Const(_) => {}
            _ => {
                v.push(Violation::new("frozen-item", line_of(it.span()), format!("`{n}` is used in a signature and must be a struct, enum, type alias or const")));
                continue;
            }
        }
        let mut idents = Idents { out: BTreeSet::new() };
        idents.visit_item(it);
        for x in idents.out {
            if by_name.contains_key(&x) && !frozen.contains(&x) {
                work.push(x);
            }
        }
    }
    for n in &ret_locals {
        if let Some(Item::Struct(_) | Item::Enum(_)) = by_name.get(n).copied() {
            let it = by_name[n];
            let attrs = match it {
                Item::Struct(s) => &s.attrs,
                Item::Enum(e) => &e.attrs,
                _ => unreachable!(),
            };
            let mut derives = BTreeSet::new();
            for a in attrs.iter().filter(|a| a.path().is_ident("derive")) {
                let _ = a.parse_nested_meta(|m| {
                    if let Some(s) = m.path.segments.last() {
                        derives.insert(s.ident.to_string());
                    }
                    Ok(())
                });
            }
            let need = ["Clone", "Debug", "PartialEq", "Eq"];
            let missing: Vec<&str> = need.iter().copied().filter(|d| !derives.contains(*d)).collect();
            if !missing.is_empty() {
                v.push(Violation::new("derive", line_of(it.span()), format!("`{n}` is returned, so it must derive {}; missing {}", need.join(", "), missing.join(", "))));
            }
        }
    }

    v.sort_by_key(|x| x.line);
    v.dedup();
    if !v.is_empty() {
        return CheckResult { violations: v, analysis: None };
    }

    // types.rs: frozen items, made public.
    let frozen_items: Vec<Item> = file.items.iter().filter(|i| item_name(i).map(|n| frozen.contains(&n)).unwrap_or(false)).map(make_pub).collect();
    let types_rs = format!(
        "//! Frozen types: every item a `pub fn` signature depends on. Shared by all versions.\n{}",
        prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items: frozen_items })
    );
    let mut spans: Vec<Span> = file.items.iter().filter(|i| item_name(i).map(|n| frozen.contains(&n)).unwrap_or(false)).map(|i| i.span()).collect();
    spans.extend(inner_attr_spans(&file));
    let reference_rs = format!("{MODULE_HEADER}{}", blank_spans(src, &spans));
    let frozen_list = file
        .items
        .iter()
        .filter_map(|i| item_name(i).filter(|n| frozen.contains(n)).map(|n| Frozen { name: n, tokens: normalize_item(i) }))
        .collect();
    CheckResult { violations: vec![], analysis: Some(Analysis { entries, frozen: frozen_list, types_rs, reference_rs }) }
}
