use vstd::prelude::*;
verus! {
fn f(x: i64) -> i64 { x.rem_euclid(8) }
fn main() {}
} // verus!
