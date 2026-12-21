use vstd::prelude::*;
#[path = "ieee64.rs"]
mod ieee64;
use ieee64::*;
use vstd::float::*;
verus! {
broadcast use group_ieee64;

// ---- x * 2.0  ==  x + x, for every x (NaN, inf, -0.0, subnormal, overflow included)

pub fn twice_mul(x: f64) -> (r: f64)
    ensures same(r, fmul(x, 2.0f64)),
{
    let r = x * 2.0;
    proof { lemma_fmul(x, 2.0f64, r); }
    r
}

pub fn twice_add(x: f64) -> (r: f64)
    ensures same(r, fmul(x, 2.0f64)),
{
    let r = x + x;
    proof {
        lit_two();
        lemma_fval_sign(x);
        assert(fval(x) * fval(2.0f64) == fval(x) + fval(x));
        assert(neg(2.0f64) == false) by { lemma_fields(2.0f64, 0x4000_0000_0000_0000u64); }
        assert(res_mul(x, 2.0f64, r));
        lemma_fmul(x, 2.0f64, r);
    }
    r
}

// ---- x / 2.0  ==  x * 0.5, for every x

pub fn half_div(x: f64) -> (r: f64)
    ensures same(r, fdiv(x, 2.0f64)),
{
    let r = x / 2.0;
    proof { lemma_fdiv(x, 2.0f64, r); }
    r
}

pub fn half_mul(x: f64) -> (r: f64)
    ensures same(r, fdiv(x, 2.0f64)),
{
    let r = x * 0.5;
    proof {
        lit_two(); lit_half();
        assert(neg(2.0f64) == false) by { lemma_fields(2.0f64, 0x4000_0000_0000_0000u64); }
        assert(neg(0.5f64) == false) by { lemma_fields(0.5f64, 0x3FE0_0000_0000_0000u64); }
        assert(fval(x) * fval(0.5f64) == fval(x) / fval(2.0f64)) by (nonlinear_arith)
            requires fval(0.5f64) == (1 as real) / (2 as real), fval(2.0f64) == (2 as real);
        assert(!is_zero(2.0f64) && !isinf(2.0f64) && !isnan(2.0f64));
        assert(!is_zero(0.5f64) && !isinf(0.5f64) && !isnan(0.5f64));
        assert(res_div(x, 2.0f64, r));
        lemma_fdiv(x, 2.0f64, r);
    }
    r
}

// ---- x - y  ==  x + (-y), for every x, y

pub fn sub_direct(x: f64, y: f64) -> (r: f64)
    ensures same(r, fsub(x, y)),
{
    let r = x - y;
    proof { lemma_fsub(x, y, r); }
    r
}

pub fn sub_via_neg(x: f64, y: f64) -> (r: f64)
    ensures same(r, fsub(x, y)),
{
    let n = vopt_fneg(y);
    let r = x + n;
    proof {
        lemma_flip(y);
        assert(n.to_bits_spec() == flip(y).to_bits_spec());
        lemma_bits_eq(n, flip(y));
        assert(res_sub(x, y, r));
        lemma_fsub(x, y, r);
    }
    r
}

} // verus!
