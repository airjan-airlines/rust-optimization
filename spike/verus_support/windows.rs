use vstd::prelude::*;
verus! {
fn n_win(a: &[u8]) -> usize { let mut c: usize = 0; for w in a.windows(2) { if c < 100 { c += 1; } } c }
fn main() {}
} // verus!
