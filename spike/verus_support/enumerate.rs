use vstd::prelude::*;
verus! {
spec fn cnt(a: Seq<u8>, n: int) -> int decreases n { if n <= 0 { 0 } else { cnt(a, n-1) + if a[n-1] == 0 { 1int } else { 0int } } }
fn zeros(a: &[u8]) -> (r: usize) ensures r == cnt(a@, a.len() as int) {
    let mut c: usize = 0;
    for (i, x) in iter: a.iter().enumerate()
        invariant c == cnt(a@, iter.index@ as int), c <= iter.index@,
    { if *x == 0 { c += 1; } }
    c
}
fn main() {}
} // verus!
