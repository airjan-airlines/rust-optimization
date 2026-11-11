//! Guardrails for LLM candidates (SPEC 6.3). Reuses the contract body rules and adds
//! frozen-signature, frozen-type and new-`pub` checks. On success returns the module text
//! to install as `candidate.rs` (line numbers preserved).
use crate::contract::*;
use crate::model::*;
use proc_macro2::Span;
use std::collections::BTreeSet;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{FnArg, Item, ReturnType};

pub struct GuardResult {
    pub violations: Vec<Violation>,
    pub module: Option<String>,
}

fn is_types_glob(u: &syn::ItemUse) -> bool {
    let s = toks(&u.tree).replace(' ', "");
    matches!(s.as_str(), "crate::types::*" | "super::types::*" | "types::*" | "self::types::*")
        || s.starts_with("crate::types::") || s.starts_with("super::types::")
}

pub fn guard(src: &str, an: &Analysis) -> GuardResult {
    let mut v = vec![];
    let nlines = src.lines().count();
    if nlines > MAX_LINES {
        v.push(Violation::new("max-lines", MAX_LINES + 1, format!("the candidate has {nlines} lines; the maximum is {MAX_LINES}")));
    }
    let file = match syn::parse_file(src) {
        Ok(f) => f,
        Err(e) => {
            v.push(Violation::new("parse-error", line_of(e.span()), e.to_string()));
            return GuardResult { violations: v, module: None };
        }
    };
    for a in &file.attrs {
        if !a.path().is_ident("doc") {
            v.push(Violation::new("attribute", line_of(a.span()), "inner attributes (`#![...]`) are not allowed"));
        }
    }

    let frozen_names: BTreeSet<String> = an.frozen.iter().map(|f| f.name.clone()).collect();
    let mut strip: Vec<Span> = inner_attr_spans(&file);
    let mut kept: Vec<&Item> = vec![];
    for it in &file.items {
        if let Item::Use(u) = it {
            if is_types_glob(u) {
                strip.push(it.span());
                continue;
            }
        }
        if let Some(n) = item_name(it) {
            if let Some(fz) = an.frozen.iter().find(|f| f.name == n) {
                if normalize_item(it) == fz.tokens {
                    strip.push(it.span()); // identical copy of a frozen type: drop it, use types.rs
                } else {
                    v.push(Violation::new("frozen-type", line_of(it.span()), format!("`{n}` is frozen (it appears in a signature); it is imported from types.rs and must not be redefined")));
                }
                continue;
            }
        }
        kept.push(it);
    }

    let mut locals: BTreeSet<String> = kept.iter().filter_map(|i| item_name(i)).collect();
    locals.extend(frozen_names.iter().cloned());
    let scope = Scope { locals };
    let mut rules = Rules::new(&scope);
    for it in &kept {
        rules.visit_item(it);
    }
    v.extend(rules.v);
    v.extend(check_recursion(&file));

    // Entry set and signatures.
    let mut seen = BTreeSet::new();
    for it in &kept {
        let Some(vis) = item_vis(it) else { continue };
        if matches!(vis, syn::Visibility::Inherited) {
            continue;
        }
        let line = line_of(it.span());
        match it {
            Item::Fn(f) => {
                let name = f.sig.ident.to_string();
                let Some(e) = an.entries.iter().find(|e| e.name == name) else {
                    v.push(Violation::new("new-pub-item", line, format!("`pub fn {name}` is not one of the original entry points; make it private")));
                    continue;
                };
                seen.insert(name.clone());
                let tys: Vec<String> = f.sig.inputs.iter().filter_map(|a| match a {
                    FnArg::Typed(pt) => Some(toks(&pt.ty)),
                    FnArg::Receiver(_) => None,
                }).collect();
                let ret = match &f.sig.output {
                    ReturnType::Default => "()".to_string(),
                    ReturnType::Type(_, t) => toks(t),
                };
                let want: Vec<String> = e.params.iter().map(|p| p.ty_src.clone()).collect();
                let generic = !f.sig.generics.params.is_empty() || f.sig.generics.where_clause.is_some();
                if tys != want || ret != e.ret_src || generic || f.sig.inputs.iter().any(|a| matches!(a, FnArg::Receiver(_))) {
                    v.push(Violation::new("signature-changed", line, format!("the signature of `{name}` changed; it must stay `{}`", e.signature)));
                }
            }
            _ => {
                let n = item_name(it).unwrap_or_else(|| "item".into());
                v.push(Violation::new("new-pub-item", line, format!("`{n}` must not be `pub`; only the original `pub fn`s may be public")));
            }
        }
    }
    for e in &an.entries {
        if !seen.contains(&e.name) {
            v.push(Violation::new("missing-pub-fn", 1, format!("`pub fn {}` is missing; every entry point must be kept with the same signature", e.name)));
        }
    }

    v.sort_by_key(|x| x.line);
    v.dedup();
    if !v.is_empty() {
        return GuardResult { violations: v, module: None };
    }
    GuardResult { violations: v, module: Some(format!("{MODULE_HEADER}{}", blank_spans(src, &strip))) }
}
