use vstd::prelude::*;
verus! {
spec fn dot(a: Seq<u8>, b: Seq<u8>, n: int) -> int decreases n {
    if n <= 0 { 0 } else { dot(a, b, n - 1) + a[n - 1] * b[n - 1] }
}

// index-loop version
fn dot_idx(a: &[u8], b: &[u8]) -> (r: u64)
    requires a.len() == b.len(), a.len() < 1000,
    ensures r == dot(a@, b@, a.len() as int),
{
    let mut s: u64 = 0;
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len(), a.len() == b.len(), a.len() < 1000, s == dot(a@, b@, i as int), s <= i * 65025,
        decreases a.len() - i,
    {
        assert(a[i as int] * b[i as int] <= 65025) by (nonlinear_arith) requires a[i as int] <= 255, b[i as int] <= 255;
        s = s + (a[i] as u64) * (b[i] as u64);
        i += 1;
    }
    s
}

// iterator version
fn dot_zip(a: &[u8], b: &[u8]) -> (r: u64)
    requires a.len() == b.len(), a.len() < 1000,
    ensures r == dot(a@, b@, a.len() as int),
{
    let mut s: u64 = 0;
    for (x, y) in iter: a.iter().zip(b.iter())
        invariant a.len() == b.len(), a.len() < 1000,
            s == dot(a@, b@, iter.index@ as int), s <= iter.index@ * 65025,
    {
        assert(*x as int * *y as int <= 65025) by (nonlinear_arith) requires *x <= 255, *y <= 255;
        s = s + (*x as u64) * (*y as u64);
    }
    s
}
fn main() {}
}
