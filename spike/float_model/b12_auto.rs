use vstd::prelude::*;
#[path = "ieee64.rs"]
mod ieee64;
use ieee64::*;
verus! {
broadcast use group_ieee64;

/// original, written as usual: no proof needed at all
pub fn mid(a: f64, b: f64) -> (r: f64)
    ensures same(r, fdiv(fadd(a, b), 2.0f64)),
{
    (a + b) / 2.0
}

/// candidate: one rewrite-rule lemma
pub fn mid_fast(a: f64, b: f64) -> (r: f64)
    ensures same(r, fdiv(fadd(a, b), 2.0f64)),
{
    proof { lemma_mul_half(fadd(a, b)); }
    (a + b) * 0.5
}

/// a longer expression: the original needs no proof either
pub fn poly(x: f64, a: f64, b: f64, c: f64) -> (r: f64)
    ensures same(r, fadd(fmul(fadd(fmul(a, x), b), x), c)),
{
    (a * x + b) * x + c
}

} // verus!
