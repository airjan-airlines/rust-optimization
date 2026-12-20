use vstd::prelude::*;
#[path = "fmodel_r.rs"]
mod fmodel;
use fmodel::*;
use vstd::float::*;
verus! {

proof fn lit_two() ensures fval(2.0f64) == (2 as real), fin(2.0f64) {
    reveal(fval);
    lemma_fields(2.0f64, 0x4000_0000_0000_0000u64);
    assert(((0x4000_0000_0000_0000u64 >> 52u64) & 0x7ffu64) == 1024u64) by (compute);
    assert((0x4000_0000_0000_0000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
    assert(p2(1024 - 1075) == (1 as real) / (pow2(51) as real));
    assert(pow2(51) == 0x8_0000_0000_0000nat) by (compute_only);
    assert((0x10_0000_0000_0000 as real) * ((1 as real) / (0x8_0000_0000_0000 as real)) == (2 as real)) by (nonlinear_arith);
}

proof fn lit_half() ensures fval(0.5f64) == (1 as real) / (2 as real), fin(0.5f64) {
    reveal(fval);
    lemma_fields(0.5f64, 0x3FE0_0000_0000_0000u64);
    assert(((0x3FE0_0000_0000_0000u64 >> 52u64) & 0x7ffu64) == 1022u64) by (compute);
    assert((0x3FE0_0000_0000_0000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
    assert(p2(1022 - 1075) == (1 as real) / (pow2(53) as real));
    assert(pow2(53) == 0x20_0000_0000_0000nat) by (compute_only);
    assert((0x10_0000_0000_0000 as real) * ((1 as real) / (0x20_0000_0000_0000 as real)) == (1 as real) / (2 as real)) by (nonlinear_arith);
}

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
