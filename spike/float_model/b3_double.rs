use vstd::prelude::*;
#[path = "fmodel_r.rs"]
mod fmodel;
use fmodel::*;
verus! {
pub open spec fn spec_double(x: f64) -> real { rnd((2 as real) * fval(x)) }
pub fn double_add(x: f64) -> (r: f64)
    requires fin(x), rabs((2 as real) * fval(x)) <= MAXF(),
    ensures fin(r), fval(r) == spec_double(x),
{
    let r = x + x;
    proof { axiom_add(x, x, r); }
    r
}
pub fn double_mul(x: f64) -> (r: f64)
    requires fin(x), rabs((2 as real) * fval(x)) <= MAXF(),
    ensures fin(r), fval(r) == spec_double(x),
{
    proof { lit_two(); }
    let r = x * 2.0;
    proof { axiom_mul(x, 2.0f64, r); }
    r
}
} // verus!
