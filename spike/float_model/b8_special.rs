use vstd::prelude::*;
#[path = "ieee64.rs"]
mod ieee64;
use ieee64::*;
use vstd::float::*;
verus! {
broadcast use group_ieee64;

/// x * 1.0 is x for every x (up to NaN payload)
pub fn times_one(x: f64) -> (r: f64)
    ensures same(r, x),
{
    let r = x * 1.0;
    proof {
        lemma_fields(1.0f64, 0x3FF0_0000_0000_0000u64);
        lit_one();
        lemma_fval_sign(x); lemma_fval_sign(r);
        if fin(x) { lemma_rnd_repr(x); lemma_fin_bound(x); lemma_consts(); }
        lemma_same_by(r, x);
    }
    r
}

/// x + (-0.0) is x for every x  (note: x + 0.0 is NOT, see below)
pub fn plus_neg_zero(x: f64, mz: f64) -> (r: f64)
    requires mz.to_bits_spec() == SIGN,  // mz is -0.0
    ensures same(r, x),
{
    let r = x + mz;
    proof {
        lemma_fields(mz, SIGN);
        lemma_fields_zero(mz);
        lemma_fval_sign(x); lemma_fval_sign(r);
        if fin(x) { lemma_rnd_repr(x); lemma_fin_bound(x); lemma_consts(); }
        lemma_same_by(r, x);
    }
    r
}

/// the rewrite  x + 0.0  ->  x  is wrong: for x = -0.0 the sum is +0.0
pub proof fn plus_zero_is_not_identity(mz: f64, z: f64)
    requires mz.to_bits_spec() == SIGN, z.to_bits_spec() == 0u64,
    ensures !same(fadd(mz, z), mz),
{
    lemma_fields(mz, SIGN); lemma_fields(z, 0u64);
    lemma_fields_zero(mz); lemma_fields_zero(z);
    lemma_res_add_exists(mz, z);
    lemma_consts();
    lemma_rnd_repr(z);
}

/// NaN is not equal to itself; comparisons with NaN are all false
pub fn nan_cmp(x: f64) -> (r: (bool, bool, bool))
    requires isnan(x),
    ensures r == (false, false, false),
{
    (x == x, x < x, x <= x)
}

/// x * 0.0 is not always 0: infinity gives NaN
pub proof fn times_zero_not_zero(inf: f64, z: f64)
    requires inf.to_bits_spec() == 0x7ff0_0000_0000_0000u64, z.to_bits_spec() == 0u64,
    ensures isnan(fmul(inf, z)),
{
    lemma_fields(z, 0u64);
    lemma_fields_zero(z);
    lemma_res_mul_exists(inf, z);
}

} // verus!
