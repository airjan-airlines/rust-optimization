//! Real-number model of f64 (spike). `fval` is DEFINED from the IEEE bits (not trusted).
//! Only the `axiom_*` lemmas (external_body) are trusted; validate.py tests them on hardware.
use vstd::prelude::*;
use vstd::float::*;
use vstd::std_specs::ops::{add_ensures, sub_ensures, mul_ensures, div_ensures};

verus! {

pub open spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

pub open spec fn p2(e: int) -> real {
    if e >= 0 { pow2(e as nat) as real } else { (1 as real) / (pow2((-e) as nat) as real) }
}

pub open spec fn fbits_exp(x: f64) -> int { ((x.to_bits_spec() >> 52u64) & 0x7ffu64) as int }
pub open spec fn fbits_man(x: f64) -> int { (x.to_bits_spec() & 0xF_FFFF_FFFF_FFFFu64) as int }

/// The exact real value of a finite f64. Opaque: proofs see it only through the axioms
/// (and `reveal(fval)` for literals).
#[verifier::opaque]
pub open spec fn fval(x: f64) -> real {
    let e = fbits_exp(x);
    let m = fbits_man(x);
    let mag = if e == 0 { (m as real) * p2(-1074) } else { ((m + 0x10_0000_0000_0000) as real) * p2(e - 1075) };
    if x.is_sign_negative_spec() { -mag } else { mag }
}

pub open spec fn fin(x: f64) -> bool { x.is_finite_spec() }

pub open spec fn rabs(r: real) -> real { if r < (0 as real) { -r } else { r } }

/// unit roundoff 2^-53
#[verifier::opaque]
pub open spec fn U() -> real { (1 as real) / (9007199254740992 as real) }

pub proof fn lemma_u()
    ensures (0 as real) < U(), (9007199254740992 as real) * U() == (1 as real), U() <= (1 as real) / (1024 as real),
{
    reveal(U);
}

/// half the smallest subnormal, 2^-1075 (absolute error floor for mul/div)
pub open spec fn ETA() -> real { p2(-1075) }

/// largest finite f64: (2^53 - 1) * 2^971
pub open spec fn MAXF() -> real { (9007199254740991 as real) * p2(971) }

// ---------------------------------------------------------------- trusted rounding axioms (M0)

#[verifier::external_body]
pub proof fn axiom_add(x: f64, y: f64, o: f64)
    requires add_ensures::<f64>(x, y, o), fin(x), fin(y), fin(o),
    ensures rabs(fval(o) - (fval(x) + fval(y))) <= U() * rabs(fval(x) + fval(y)),
{}

#[verifier::external_body]
pub proof fn axiom_sub(x: f64, y: f64, o: f64)
    requires sub_ensures::<f64>(x, y, o), fin(x), fin(y), fin(o),
    ensures rabs(fval(o) - (fval(x) - fval(y))) <= U() * rabs(fval(x) - fval(y)),
{}

#[verifier::external_body]
pub proof fn axiom_mul(x: f64, y: f64, o: f64)
    requires mul_ensures::<f64>(x, y, o), fin(x), fin(y), fin(o),
    ensures rabs(fval(o) - fval(x) * fval(y)) <= U() * rabs(fval(x) * fval(y)) + ETA(),
{}

#[verifier::external_body]
pub proof fn axiom_div(x: f64, y: f64, o: f64)
    requires div_ensures::<f64>(x, y, o), fin(x), fin(y), fin(o), fval(y) != (0 as real),
    ensures rabs(fval(o) - fval(x) / fval(y)) <= U() * rabs(fval(x) / fval(y)) + ETA(),
{}

/// No overflow: a finite exact result of at most MAXF rounds to a finite value.
#[verifier::external_body]
pub proof fn axiom_add_fin(x: f64, y: f64, o: f64)
    requires add_ensures::<f64>(x, y, o), fin(x), fin(y), rabs(fval(x) + fval(y)) <= MAXF(),
    ensures fin(o),
{}

} // verus!
