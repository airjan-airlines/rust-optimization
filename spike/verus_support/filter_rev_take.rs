use vstd::prelude::*;
verus! {
fn last_three_nonzero(a: &[u8]) -> (r: usize) {
    let mut c: usize = 0;
    for x in iter: a.iter().rev().skip(1).take(3).filter(|x: &&u8| **x != 0)
        invariant c <= 3,
    { if c < 3 { c += 1; } }
    c
}
fn main() {}
} // verus!
