use vstd::prelude::*;
#[path = "fmodel_r.rs"]
mod fmodel;
use fmodel::*;
use vstd::float::*;
verus! {

pub open spec fn spec_half(x: f64) -> real { rnd(fval(x) / (2 as real)) }

/// original
pub fn half_div(x: f64) -> (r: f64)
    requires fin(x),
    ensures fin(r), fval(r) == spec_half(x),
{
    proof { lit_two(); axiom_fin_bound(x); }
    let r = x / 2.0;
    proof {
        assert(rabs(fval(x) / (2 as real)) <= MAXF()) by (nonlinear_arith) requires rabs(fval(x)) <= MAXF();
        axiom_div(x, 2.0f64, r);
    }
    r
}

/// candidate: multiply by the reciprocal (exact equality, same float)
pub fn half_mul(x: f64) -> (r: f64)
    requires fin(x),
    ensures fin(r), fval(r) == spec_half(x),
{
    proof { lit_half(); axiom_fin_bound(x); }
    let r = x * 0.5;
    proof {
        assert(fval(x) * ((1 as real) / (2 as real)) == fval(x) / (2 as real)) by (nonlinear_arith);
        assert(rabs(fval(x) / (2 as real)) <= MAXF()) by (nonlinear_arith) requires rabs(fval(x)) <= MAXF();
        axiom_mul(x, 0.5f64, r);
    }
    r
}

} // verus!
