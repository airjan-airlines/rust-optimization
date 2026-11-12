//! Kani miter + reference-sanity harnesses (SPEC section 5), from signatures only.
//! The order of `kani::any()` calls here must match `Feed` in the runner support lib:
//! params in order; for slices, N element values then the length; for strings, N bytes then
//! the length; for `&[&str]`, each string (bytes, length) then the count; for structs, fields
//! in declaration order (`Option<T>`: T first, then the `Some` flag).
use crate::gen::runner::param_structs;
use crate::model::*;

pub fn equiv_name(f: &str) -> String {
    format!("equiv_{f}")
}
pub fn sanity_name(f: &str) -> String {
    format!("sanity_{f}")
}
pub fn lemma_name(f: &str) -> String {
    format!("lemma_{f}")
}

/// Std models applied (on both sides) to every harness of a paste that uses strings.
/// (original path, model path) pairs; the models live in core/kani/models.rs.
pub const STUBS: &[(&str, &str)] = &[
    ("core::slice::memchr::memchr", "crate::models::memchr"),
    ("core::slice::memchr::memrchr", "crate::models::memrchr"),
];

/// Expression building a symbolic value of a struct-field type. Mirrors `feed_expr` in
/// gen/runner.rs call for call.
fn kani_expr(t: &Ty) -> String {
    match t {
        Ty::Str { bound } => format!("vlab_string::<{bound}>()"),
        Ty::Opt { inner } => format!("{{ let x = {}; if kani::any::<bool>() {{ Some(x) }} else {{ None }} }}", kani_expr(inner)),
        Ty::Struct { name, .. } => format!("vlab_any_{name}()"),
        _ => format!("kani::any::<{}>()", t.rust()),
    }
}

/// Statements that build symbolic inputs, plus the `kani::assume` for `@requires`.
fn inputs(e: &Entry) -> String {
    let mut s = String::new();
    let mut views = String::new();
    for p in &e.params {
        let n = &p.name;
        match &p.kind {
            ParamKind::Value { ty } => {
                s += &format!("    let {n}: {} = kani::any();\n", ty.rust());
            }
            ParamKind::RefArray { elem, len } => {
                s += &format!("    let {n}__val: [{}; {len}] = kani::any();\n", elem.rust());
                views += &format!("let {n} = &{n}__val; ");
            }
            ParamKind::Slice { elem, bound } | ParamKind::MutSlice { elem, bound } => {
                s += &format!("    let {n}__buf: [{}; {bound}] = kani::any();\n", elem.rust());
                s += &format!("    let {n}__len: usize = kani::any();\n");
                s += &format!("    kani::assume({n}__len <= {bound});\n");
                views += &format!("let {n}: &[{}] = &{n}__buf[..{n}__len]; ", elem.rust());
            }
            ParamKind::MutArray { elem, len } => {
                s += &format!("    let {n}__init: [{}; {len}] = kani::any();\n", elem.rust());
                views += &format!("let {n} = &{n}__init; ");
            }
            ParamKind::Str { bound } => {
                s += &format!("    let {n}__buf: [u8; {bound}] = kani::any();\n");
                s += &format!("    let {n}__len: usize = kani::any();\n");
                s += &format!("    kani::assume({n}__len <= {bound});\n");
                s += &format!("    let {n}: &str = vlab_str(&{n}__buf, {n}__len);\n");
            }
            ParamKind::StrSlice { bound, elem_bound } => {
                let mut items = vec![];
                for i in 0..*bound {
                    s += &format!("    let {n}__b{i}: [u8; {elem_bound}] = kani::any();\n");
                    s += &format!("    let {n}__l{i}: usize = kani::any();\n");
                    s += &format!("    kani::assume({n}__l{i} <= {elem_bound});\n");
                    items.push(format!("vlab_str(&{n}__b{i}, {n}__l{i})"));
                }
                s += &format!("    let {n}__arr: [&str; {bound}] = [{}];\n", items.join(", "));
                s += &format!("    let {n}__len: usize = kani::any();\n");
                s += &format!("    kani::assume({n}__len <= {bound});\n");
                s += &format!("    let {n}: &[&str] = &{n}__arr[..{n}__len];\n");
            }
            ParamKind::Ref { ty } => {
                s += &format!("    let {n}__val: {} = {};\n", ty.rust(), kani_expr(ty));
                views += &format!("let {n} = &{n}__val; ");
            }
        }
    }
    if !e.requires.is_empty() {
        let req = e.requires.iter().map(|r| format!("({r})")).collect::<Vec<_>>().join(" && ");
        s += &format!("    kani::assume({{ {views}{req} }});\n");
    }
    s += "    kani::cover!(true, \"inputs reachable\");\n";
    s
}

/// Argument list for one version; `tag` names its private copies of `&mut` buffers.
fn args(e: &Entry, tag: &str) -> (String, String) {
    let mut pre = String::new();
    let mut a = vec![];
    for p in &e.params {
        let n = &p.name;
        match &p.kind {
            ParamKind::Value { .. } | ParamKind::Str { .. } | ParamKind::StrSlice { .. } => a.push(n.clone()),
            ParamKind::RefArray { .. } | ParamKind::Ref { .. } => a.push(format!("&{n}__val")),
            ParamKind::Slice { .. } => a.push(format!("&{n}__buf[..{n}__len]")),
            ParamKind::MutSlice { .. } => {
                pre += &format!("    let mut {n}__{tag} = {n}__buf;\n");
                a.push(format!("&mut {n}__{tag}[..{n}__len]"));
            }
            ParamKind::MutArray { .. } => {
                pre += &format!("    let mut {n}__{tag} = {n}__init;\n");
                a.push(format!("&mut {n}__{tag}"));
            }
        }
    }
    (pre, a.join(", "))
}

/// Does this paste need the string machinery (helpers, std models)?
pub fn string_mode(entries: &[Entry]) -> bool {
    entries.iter().any(|e| e.uses_strings() || e.ret_src.contains("String") || e.ret_src.contains("Vec"))
}

const STR_HELPERS: &str = r#"/// ASCII text of `len <= N` bytes. The ASCII restriction is an input assumption of the proof.
fn vlab_str<const N: usize>(b: &[u8; N], len: usize) -> &str {
    let mut i = 0;
    while i < N {
        kani::assume(b[i] < 128);
        i += 1;
    }
    // SAFETY: every byte is ASCII, so any prefix is valid UTF-8.
    unsafe { core::str::from_utf8_unchecked(&b[..len]) }
}

fn vlab_string<const N: usize>() -> String {
    let b: [u8; N] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= N);
    String::from(vlab_str(&b, len))
}

"#;

pub fn harnesses(entries: &[Entry]) -> String {
    let mut s = String::from(
        "//! Generated by vlab gen from signatures and annotations. The LLM never sees this file.\n\
         use crate::types::*;\nuse crate::{candidate, reference};\n\n",
    );
    let strings = string_mode(entries);
    let mut stub_attrs = String::new();
    if strings {
        s += STR_HELPERS;
        for t in param_structs(entries) {
            if let Ty::Struct { name, fields } = &t {
                let fs: Vec<String> = fields.iter().map(|(n, ft)| format!("{n}: {}", kani_expr(ft))).collect();
                s += &format!("fn vlab_any_{name}() -> {name} {{\n    {name} {{ {} }}\n}}\n\n", fs.join(", "));
            }
        }
        for (orig, model) in STUBS {
            stub_attrs += &format!("#[kani::stub({orig}, {model})]\n");
        }
    }
    for e in entries {
        let f = &e.name;
        let ins = inputs(e);
        let (pre_r, args_r) = args(e, "ref");
        let (pre_c, args_c) = args(e, "cand");
        if let Some(m) = &e.model {
            // Lemma: the model equals the reference fn on every input (scalar params only).
            s += &format!("#[kani::proof]\n#[kani::unwind({})]\n{stub_attrs}fn {}() {{\n{ins}{pre_r}", e.unwind, lemma_name(f));
            s += &format!("    assert!(reference::{f}({args_r}) == reference::{m}({args_r}), \"model `{m}` equals `{f}`\");\n}}\n\n");
        }
        // Compositional proof: modelled callees are replaced inside the reference.
        let mut stub_attrs = stub_attrs.clone();
        for (g, m) in &e.model_stubs {
            stub_attrs += &format!("#[kani::stub(crate::reference::{g}, crate::reference::{m})]\n");
        }
        // Miter: reference vs candidate on the same symbolic inputs.
        s += &format!("#[kani::proof]\n#[kani::unwind({})]\n{stub_attrs}fn {}() {{\n{ins}{pre_r}{pre_c}", e.unwind, equiv_name(f));
        s += &format!("    let r_ref = reference::{f}({args_r});\n    let r_cand = candidate::{f}({args_c});\n");
        s += &format!("    assert!(r_ref == r_cand, \"equiv: return value of {f}\");\n");
        for p in e.params.iter().filter(|p| p.kind.is_mut()) {
            let n = &p.name;
            let cmp = if p.kind.is_slice() {
                format!("{n}__ref[..{n}__len] == {n}__cand[..{n}__len]")
            } else {
                format!("{n}__ref == {n}__cand")
            };
            s += &format!("    assert!({cmp}, \"equiv: `{n}` after {f}\");\n");
        }
        s += "}\n\n";
        // Sanity: the reference alone must be panic-free and loop-bounded.
        s += &format!("#[kani::proof]\n#[kani::unwind({})]\n{stub_attrs}fn {}() {{\n{ins}{pre_r}", e.unwind, sanity_name(f));
        s += &format!("    let _r = reference::{f}({args_r});\n}}\n\n");
    }
    s
}
