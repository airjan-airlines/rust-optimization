//! Real-number model of f64, ROUNDING-FUNCTION variant (spike). `fval` is DEFINED from the IEEE bits (not trusted).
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

/// Literal helper: from a float's known bit pattern to its fields (proved, not trusted).
pub proof fn lemma_fields(x: f64, b: u64)
    requires x.to_bits_spec() == b,
    ensures fbits_exp(x) == ((b >> 52u64) & 0x7ffu64) as int, fbits_man(x) == (b & 0xF_FFFF_FFFF_FFFFu64) as int,
        x.is_sign_negative_spec() == (b >= 0x8000_0000_0000_0000u64),
{}

// ---------------------------------------------------------------- constants (proved)

pub proof fn lemma_pow2_pos(n: nat)
    ensures pow2(n) >= 1,
    decreases n,
{
    if n > 0 { lemma_pow2_pos((n - 1) as nat); }
}

pub proof fn lemma_consts()
    ensures
        (0 as real) < ETA(), ETA() <= (1 as real),
        MAXF() >= (9007199254740991 as real),
        (0 as real) < U(), U() <= (1 as real) / (1024 as real),
        (0 as real) < UT(), UT() <= U(),
{
    lemma_pow2_pos(1075);
    lemma_pow2_pos(971);
    assert(ETA() == (1 as real) / (pow2(1075) as real));
    assert((1 as real) / (pow2(1075) as real) <= (1 as real)) by (nonlinear_arith) requires pow2(1075) >= 1;
    assert((1 as real) / (pow2(1075) as real) > (0 as real)) by (nonlinear_arith) requires pow2(1075) >= 1;
    assert(MAXF() == (9007199254740991 as real) * (pow2(971) as real));
    assert((9007199254740991 as real) * (pow2(971) as real) >= (9007199254740991 as real)) by (nonlinear_arith) requires pow2(971) >= 1;
    lemma_u();
    reveal(UT);
    assert(U() / ((1 as real) + U()) <= U()) by (nonlinear_arith) requires (0 as real) < U();
    assert(U() / ((1 as real) + U()) > (0 as real)) by (nonlinear_arith) requires (0 as real) < U();
}

// ---------------------------------------------------------------- literals (proved)

pub proof fn lit_two() ensures fval(2.0f64) == (2 as real), fin(2.0f64) {
    reveal(fval);
    lemma_fields(2.0f64, 0x4000_0000_0000_0000u64);
    assert(((0x4000_0000_0000_0000u64 >> 52u64) & 0x7ffu64) == 1024u64) by (compute);
    assert((0x4000_0000_0000_0000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
    assert(p2(1024 - 1075) == (1 as real) / (pow2(51) as real));
    assert(pow2(51) == 0x8_0000_0000_0000nat) by (compute_only);
    assert((0x10_0000_0000_0000 as real) * ((1 as real) / (0x8_0000_0000_0000 as real)) == (2 as real)) by (nonlinear_arith);
}

pub proof fn lit_half() ensures fval(0.5f64) == (1 as real) / (2 as real), fin(0.5f64) {
    reveal(fval);
    lemma_fields(0.5f64, 0x3FE0_0000_0000_0000u64);
    assert(((0x3FE0_0000_0000_0000u64 >> 52u64) & 0x7ffu64) == 1022u64) by (compute);
    assert((0x3FE0_0000_0000_0000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
    assert(p2(1022 - 1075) == (1 as real) / (pow2(53) as real));
    assert(pow2(53) == 0x20_0000_0000_0000nat) by (compute_only);
    assert((0x10_0000_0000_0000 as real) * ((1 as real) / (0x20_0000_0000_0000 as real)) == (1 as real) / (2 as real)) by (nonlinear_arith);
}

pub proof fn lit_zero() ensures fval(0.0f64) == (0 as real), fin(0.0f64) {
    reveal(fval);
    lemma_fields(0.0f64, 0u64);
    assert(((0u64 >> 52u64) & 0x7ffu64) == 0u64) by (compute);
    assert((0u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
}

// ---------------------------------------------------------------- trusted: rounding is a function

/// Round-to-nearest-even of an exact real (an unknown function; only its properties below).
pub uninterp spec fn rnd(r: real) -> real;

/// tighter relative bound u/(1+u)
#[verifier::opaque]
pub open spec fn UT() -> real { U() / ((1 as real) + U()) }

#[verifier::external_body]
pub proof fn axiom_add(x: f64, y: f64, o: f64)
    requires add_ensures::<f64>(x, y, o), fin(x), fin(y), rabs(fval(x) + fval(y)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(x) + fval(y)),
{}

#[verifier::external_body]
pub proof fn axiom_sub(x: f64, y: f64, o: f64)
    requires sub_ensures::<f64>(x, y, o), fin(x), fin(y), rabs(fval(x) - fval(y)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(x) - fval(y)),
{}

#[verifier::external_body]
pub proof fn axiom_mul(x: f64, y: f64, o: f64)
    requires mul_ensures::<f64>(x, y, o), fin(x), fin(y), rabs(fval(x) * fval(y)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(x) * fval(y)),
{}

#[verifier::external_body]
pub proof fn axiom_div(x: f64, y: f64, o: f64)
    requires div_ensures::<f64>(x, y, o), fin(x), fin(y), fval(y) != (0 as real), rabs(fval(x) / fval(y)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(x) / fval(y)),
{}

/// error of rounding (relative + subnormal floor), standard and tight constants
#[verifier::external_body]
pub proof fn axiom_rnd_err(r: real)
    requires rabs(r) <= MAXF(),
    ensures
        rabs(rnd(r) - r) <= U() * rabs(r) + ETA(),
        rabs(rnd(r) - r) <= UT() * rabs(r) + ETA(),
{}

/// sums/differences of two floats round with no absolute term (subnormal sums are exact)
#[verifier::external_body]
pub proof fn axiom_rnd_err_sum(x: f64, y: f64)
    requires fin(x), fin(y), rabs(fval(x) + fval(y)) <= MAXF(),
    ensures
        rabs(rnd(fval(x) + fval(y)) - (fval(x) + fval(y))) <= U() * rabs(fval(x) + fval(y)),
        rabs(rnd(fval(x) + fval(y)) - (fval(x) + fval(y))) <= UT() * rabs(fval(x) + fval(y)),
{}

/// representable values round to themselves
#[verifier::external_body]
pub proof fn axiom_rnd_repr(z: f64)
    requires fin(z),
    ensures rnd(fval(z)) == fval(z),
{}

#[verifier::external_body]
pub proof fn axiom_rnd_mono(r1: real, r2: real)
    requires r1 <= r2,
    ensures rnd(r1) <= rnd(r2),
{}

#[verifier::external_body]
pub proof fn axiom_rnd_neg(r: real)
    ensures rnd(-r) == -rnd(r),
{}

/// doubling a float is exact unless it overflows
#[verifier::external_body]
pub proof fn axiom_rnd_double(x: f64)
    requires fin(x), rabs((2 as real) * fval(x)) <= MAXF(),
    ensures rnd((2 as real) * fval(x)) == (2 as real) * fval(x),
{}

/// Sterbenz: y/2 <= x <= 2y  ==>  x - y is exact
#[verifier::external_body]
pub proof fn axiom_sterbenz(x: f64, y: f64)
    requires fin(x), fin(y), (0 as real) <= fval(y), fval(y) <= (2 as real) * fval(x), fval(x) <= (2 as real) * fval(y),
    ensures rnd(fval(x) - fval(y)) == fval(x) - fval(y),
{}

/// finite floats are at most MAXF in magnitude (a fact about the `fval` definition)
#[verifier::external_body]
pub proof fn axiom_fin_bound(x: f64)
    requires fin(x),
    ensures rabs(fval(x)) <= MAXF(),
{}

/// equal nonzero values are equal floats (bits are determined by the value; only 0 has two)
#[verifier::external_body]
pub proof fn axiom_val_eq(a: f64, b: f64)
    requires fin(a), fin(b), fval(a) == fval(b), fval(a) != (0 as real),
    ensures a == b,
{}

} // verus!
