use vstd::prelude::*;
verus! {
fn eq(x: f64, y: f64) { let a = x * y; let b = x * y; assert(a == b); }
fn main() {}
} // verus!
