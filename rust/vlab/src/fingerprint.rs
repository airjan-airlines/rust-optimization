//! Which entry points actually changed between two module versions. A function's
//! fingerprint is the normalized source of everything it can reach: itself plus the local
//! helpers, consts and types it references, transitively. Benchmark differences on
//! unchanged functions are pure measurement noise (code layout), so they are ignored.
use crate::contract::{item_name, Idents};
use crate::model::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use syn::visit::Visit;
use syn::Item;

fn norm(i: &Item) -> String {
    let mut i = i.clone();
    let strip = |a: &mut Vec<syn::Attribute>| a.retain(|x| !x.path().is_ident("doc"));
    match &mut i {
        Item::Fn(f) => strip(&mut f.attrs),
        Item::Const(c) => strip(&mut c.attrs),
        Item::Static(s) => strip(&mut s.attrs),
        Item::Struct(s) => strip(&mut s.attrs),
        Item::Enum(e) => strip(&mut e.attrs),
        Item::Type(t) => strip(&mut t.attrs),
        _ => {}
    }
    prettyplease::unparse(&syn::File { shebang: None, attrs: vec![], items: vec![i] })
}

pub fn fingerprints(src: &str, entries: &[Entry]) -> Option<BTreeMap<String, String>> {
    let file = syn::parse_file(src).ok()?;
    let by_name: HashMap<String, &Item> = file.items.iter().filter_map(|i| item_name(i).map(|n| (n, i))).collect();
    // `use` items can change meaning of any function; fold them into every fingerprint.
    let uses: String = file.items.iter().filter(|i| matches!(i, Item::Use(_))).map(norm).collect();
    let mut out = BTreeMap::new();
    for e in entries {
        let mut seen = BTreeSet::new();
        let mut work = vec![e.name.clone()];
        while let Some(n) = work.pop() {
            let Some(it) = by_name.get(&n) else { continue };
            if !seen.insert(n) {
                continue;
            }
            let mut ids = Idents { out: BTreeSet::new() };
            ids.visit_item(it);
            work.extend(ids.out.into_iter().filter(|x| by_name.contains_key(x) && !seen.contains(x)));
        }
        let fp: String = seen.iter().map(|n| norm(by_name[n])).collect::<Vec<_>>().join("\n");
        out.insert(e.name.clone(), format!("{uses}{fp}"));
    }
    Some(out)
}
