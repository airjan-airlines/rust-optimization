use vstd::prelude::*;
verus! {
fn p(x: u32) -> u32 { (x & 7).pow(2) }
fn main() {}
} // verus!
