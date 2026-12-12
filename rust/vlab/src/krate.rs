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
    syn::parse_file(&o.stdout).map_err(|e| format!("could not parse rustc's expansion: {e}"))
}

struct Normalize;
impl VisitMut for Normalize {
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
fn collect(items: &[syn::Item], path: &str, out: &mut BTreeMap<String, String>) {
    for it in items {
        let mut it = it.clone();
        Normalize.visit_item_mut(&mut it);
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
                insert_unique(out, format!("{path}{head} {{header}}"), hdr.to_token_stream().to_string());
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
            match serde_json::to_string(&m).map_err(|e| e.to_string()).and_then(|s| std::fs::write(out, s).map_err(|e| e.to_string())) {
                Ok(()) => json!({ "ok": true, "items": m.len() }),
                Err(e) => json!({ "ok": false, "error": e }),
            }
        }
    }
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
    for (k, v) in &base {
        match now.get(k) {
            None => diffs.push(json!({ "item": k, "kind": "missing", "msg": format!("`{k}` is missing after erasing ghost code") })),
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
