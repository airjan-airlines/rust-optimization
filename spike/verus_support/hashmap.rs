use vstd::prelude::*;
verus! {
use std::collections::HashMap;
fn f(m: &mut HashMap<u64, u64>) -> u64 { m.insert(1, 2); match m.get(&1) { Some(v) => *v, None => 0 } }
fn main() {}
} // verus!
