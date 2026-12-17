use vstd::prelude::*;
verus! {
fn n_chunks(a: &[u8]) -> usize { let mut c: usize = 0; for ch in a.chunks_exact(4) { if c < 100 { c += 1; } } c }
fn main() {}
} // verus!
