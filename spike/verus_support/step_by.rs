use vstd::prelude::*;
verus! {
fn every_other(a: &[u8]) -> usize { let mut c: usize = 0; for i in (0..a.len()).step_by(2) { if c < 100 { c += 1; } } c }
fn main() {}
} // verus!
