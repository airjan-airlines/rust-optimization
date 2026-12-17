use vstd::prelude::*;
verus! {
spec fn total(a: Seq<u8>, n: int) -> int decreases n { if n <= 0 { 0 } else { total(a, n-1) + a[n-1] } }
fn sum(a: &[u8]) -> (r: u64) requires a.len() < 1000 ensures r == total(a@, a.len() as int) {
    let mut s: u64 = 0;
    for x in iter: a.iter()
        invariant a.len() < 1000, s == total(a@, iter.index@ as int), s <= iter.index@ * 255,
    { s = s + *x as u64; }
    s
}
fn sum_fold(a: &[u8]) -> (r: u64) requires a.len() < 1000 {
    a.iter().fold(0u64, |acc: u64, x: &u8| acc.wrapping_add(*x as u64))
}
fn main() {}
} // verus!
