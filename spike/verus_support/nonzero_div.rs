use vstd::prelude::*;
verus! {
use std::num::NonZeroUsize;
fn f(x: usize, n: NonZeroUsize) -> usize { x / n }
fn main() {}
} // verus!
