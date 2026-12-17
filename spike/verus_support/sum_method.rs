use vstd::prelude::*;
verus! {
fn s(a: &[u8]) -> u64 { a.iter().map(|x: &u8| *x as u64).sum() }
fn main() {}
} // verus!
