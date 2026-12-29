//! IEEE 754 binary64 (`f64`) for Verus.
//!
//! Layout:
//!   1. Encoding     - what a float's bits mean (`fval`, NaN, inf, sign). DEFINITIONS.
//!   2. Rounding     - round-to-nearest, ties-to-even, as a predicate on floats. DEFINITIONS.
//!   3. Semantics    - what each operation returns (IEEE 754-2019 §5-7, Rust RFC 3514). DEFINITIONS.
//!   4. Trusted      - (a) Rust's operations behave as section 3 says;
//!                     (b) facts about the set of binary64 numbers;
//!                     (c) library functions (exp, sin, powf, ...) as black boxes: same
//!                         inputs give the same outputs, nothing else is assumed.
//!                     Every item is tested against this machine by validate_ieee.py.
//!   5. Derived      - error bounds, exactness, uniqueness, exact spec functions. PROVED.
//!
//! Proof authors use section 5 (and `broadcast use group_ieee64;` to give every float
//! operation in their code its IEEE meaning automatically).
#![allow(non_snake_case)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::float::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::ops::{neg_ensures, add_ensures, sub_ensures, mul_ensures, div_ensures};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::{eq_ensures, ne_ensures, lt_ensures, le_ensures, gt_ensures, ge_ensures};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::SumSpec;

verus! {

// ============================================================================ 1. encoding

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

/// The exact real value of a finite f64, read off its bits.
#[verifier::opaque]
pub open spec fn fval(x: f64) -> real {
    let e = fbits_exp(x);
    let m = fbits_man(x);
    let mag = if e == 0 { (m as real) * p2(-1074) } else { ((m + 0x10_0000_0000_0000) as real) * p2(e - 1075) };
    if x.is_sign_negative_spec() { -mag } else { mag }
}

pub open spec fn fin(x: f64) -> bool { x.is_finite_spec() }
pub open spec fn isnan(x: f64) -> bool { x.is_nan_spec() }
pub open spec fn isinf(x: f64) -> bool { x.is_infinite_spec() }
/// sign bit
pub open spec fn neg(x: f64) -> bool { x.is_sign_negative_spec() }
pub open spec fn even(x: f64) -> bool { fbits_man(x) % 2 == 0 }
pub open spec fn rabs(r: real) -> real { if r < (0 as real) { -r } else { r } }

/// One standard NaN, and a float with every NaN replaced by it.
pub open spec fn cnan() -> f64 { choose|f: f64| f.to_bits_spec() == 0x7ff8_0000_0000_0000u64 }
pub open spec fn canon(x: f64) -> f64 { if isnan(x) { cnan() } else { x } }

/// Equal as IEEE results: identical bits, or both NaN (Rust does not fix NaN bit patterns).
pub open spec fn same(a: f64, b: f64) -> bool { canon(a) == canon(b) }
pub open spec fn same_raw(a: f64, b: f64) -> bool { (isnan(a) && isnan(b)) || a == b }
/// `same` for every element: contracts for slice / Vec outputs (`same_seq(final(dst)@, E)`)
pub open spec fn same_seq(a: Seq<f64>, b: Seq<f64>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] same(a[i], b[i])
}

pub const SIGN: u64 = 0x8000_0000_0000_0000u64;

/// unit roundoff 2^-53
#[verifier::opaque]
pub open spec fn U() -> real { (1 as real) / (9007199254740992 as real) }
/// tight relative bound u/(1+u)
#[verifier::opaque]
pub open spec fn UT() -> real { U() / ((1 as real) + U()) }
/// half the smallest subnormal, 2^-1075
pub open spec fn ETA() -> real { p2(-1075) }
/// smallest normal, 2^-1022
pub open spec fn TINY() -> real { p2(-1022) }
/// largest finite: (2^53 - 1) * 2^971
pub open spec fn MAXF() -> real { (9007199254740991 as real) * p2(971) }
/// overflow threshold: exact results with |r| >= 2^1024 - 2^970 round to infinity
pub open spec fn OVF() -> real { p2(1024) - p2(970) }

// ============================================================================ 2. rounding

/// f is a closest finite float to r
pub open spec fn nearest(r: real, f: f64) -> bool {
    fin(f) && forall|g: f64| fin(g) ==> rabs(fval(f) - r) <= rabs(#[trigger] fval(g) - r)
}

/// f is the round-to-nearest-ties-to-even result for r
pub open spec fn rne(r: real, f: f64) -> bool {
    nearest(r, f) && forall|g: f64| #[trigger] nearest(r, g) && fval(g) != fval(f) ==> even(f)
}

/// value of the correctly rounded r (meaningful for |r| < OVF)
pub open spec fn rnd(r: real) -> real { fval(choose|f: f64| rne(r, f)) }

/// f is a closest non-negative float to sqrt(v), stated without square roots:
/// for every other float g >= 0, the midpoint of f and g lies on g's far side of sqrt(v).
pub open spec fn nearest_sqrt(v: real, f: f64) -> bool {
    fin(f) && fval(f) >= (0 as real) && forall|g: f64| fin(g) && #[trigger] fval(g) >= (0 as real) ==> {
        let m = (fval(f) + fval(g)) / (2 as real);
        (fval(g) < fval(f) ==> m * m <= v) && (fval(g) > fval(f) ==> v <= m * m)
    }
}

pub open spec fn rne_sqrt(v: real, f: f64) -> bool {
    nearest_sqrt(v, f) && forall|g: f64| #[trigger] nearest_sqrt(v, g) && fval(g) != fval(f) ==> even(f)
}

pub open spec fn rnd_sqrt(v: real) -> real { fval(choose|f: f64| rne_sqrt(v, f)) }

// ============================================================================ 3. semantics

/// o is the IEEE result of an operation whose exact value is r
/// (zneg = sign to use if the result is zero)
pub open spec fn rounded(r: real, zneg: bool, o: f64) -> bool {
    if rabs(r) >= OVF() {
        isinf(o) && neg(o) == (r < (0 as real))
    } else {
        fin(o) && fval(o) == rnd(r) && (fval(o) == (0 as real) ==> neg(o) == zneg)
    }
}

pub open spec fn inf_res(o: f64, s: bool) -> bool { isinf(o) && neg(o) == s }

pub open spec fn res_add(x: f64, y: f64, o: f64) -> bool {
    let r = fval(x) + fval(y);
    if isnan(x) || isnan(y) { isnan(o) }
    else if isinf(x) && isinf(y) { if neg(x) != neg(y) { isnan(o) } else { inf_res(o, neg(x)) } }
    else if isinf(x) { inf_res(o, neg(x)) }
    else if isinf(y) { inf_res(o, neg(y)) }
    else { rounded(r, if r == (0 as real) { neg(x) && neg(y) } else { r < (0 as real) }, o) }
}

pub open spec fn res_sub(x: f64, y: f64, o: f64) -> bool {
    let r = fval(x) - fval(y);
    if isnan(x) || isnan(y) { isnan(o) }
    else if isinf(x) && isinf(y) { if neg(x) == neg(y) { isnan(o) } else { inf_res(o, neg(x)) } }
    else if isinf(x) { inf_res(o, neg(x)) }
    else if isinf(y) { inf_res(o, !neg(y)) }
    else { rounded(r, if r == (0 as real) { neg(x) && !neg(y) } else { r < (0 as real) }, o) }
}

pub open spec fn is_zero(x: f64) -> bool { fin(x) && fval(x) == (0 as real) }

pub open spec fn res_mul(x: f64, y: f64, o: f64) -> bool {
    let s = neg(x) != neg(y);
    if isnan(x) || isnan(y) { isnan(o) }
    else if (isinf(x) && is_zero(y)) || (isinf(y) && is_zero(x)) { isnan(o) }
    else if isinf(x) || isinf(y) { inf_res(o, s) }
    else { rounded(fval(x) * fval(y), s, o) }
}

pub open spec fn res_div(x: f64, y: f64, o: f64) -> bool {
    let s = neg(x) != neg(y);
    if isnan(x) || isnan(y) { isnan(o) }
    else if (isinf(x) && isinf(y)) || (is_zero(x) && is_zero(y)) { isnan(o) }
    else if isinf(x) { inf_res(o, s) }
    else if isinf(y) { is_zero(o) && neg(o) == s }
    else if is_zero(y) { inf_res(o, s) }
    else { rounded(fval(x) / fval(y), s, o) }
}

/// negation and absolute value only touch the sign bit (also for NaN)
pub open spec fn res_neg(x: f64, o: f64) -> bool { o.to_bits_spec() == x.to_bits_spec() ^ SIGN }
pub open spec fn res_abs(x: f64, o: f64) -> bool { o.to_bits_spec() == x.to_bits_spec() & !SIGN }

pub open spec fn res_sqrt(x: f64, o: f64) -> bool {
    if isnan(x) { isnan(o) }
    else if is_zero(x) { o == x }
    else if neg(x) { isnan(o) }
    else if isinf(x) { o == x }
    else { fin(o) && !neg(o) && fval(o) == rnd_sqrt(fval(x)) }
}

/// fused multiply-add a*b + c with a single rounding
pub open spec fn res_fma(a: f64, b: f64, c: f64, o: f64) -> bool {
    let s = neg(a) != neg(b);
    let p = fval(a) * fval(b);
    let r = p + fval(c);
    if isnan(a) || isnan(b) || isnan(c) { isnan(o) }
    else if (isinf(a) && is_zero(b)) || (isinf(b) && is_zero(a)) { isnan(o) }
    else if isinf(a) || isinf(b) { if isinf(c) && neg(c) != s { isnan(o) } else { inf_res(o, s) } }
    else if isinf(c) { inf_res(o, neg(c)) }
    else {
        rounded(r, if r == (0 as real) { p == (0 as real) && fval(c) == (0 as real) && s && neg(c) } else { r < (0 as real) }, o)
    }
}

/// ordering on non-NaN floats (infinities at the ends, +0 and -0 equal)
pub open spec fn key_lt(x: f64, y: f64) -> bool {
    if isinf(x) { neg(x) && !(isinf(y) && neg(y)) }
    else if isinf(y) { !neg(y) }
    else { fval(x) < fval(y) }
}
pub open spec fn key_eq(x: f64, y: f64) -> bool {
    if isinf(x) || isinf(y) { isinf(x) && isinf(y) && neg(x) == neg(y) } else { fval(x) == fval(y) }
}
pub open spec fn cmp_lt(x: f64, y: f64) -> bool { !isnan(x) && !isnan(y) && key_lt(x, y) }
pub open spec fn cmp_eq(x: f64, y: f64) -> bool { !isnan(x) && !isnan(y) && key_eq(x, y) }
pub open spec fn cmp_le(x: f64, y: f64) -> bool { cmp_lt(x, y) || cmp_eq(x, y) }

/// integer -> f64 (`n as f64`): correctly rounded, zero is +0
pub open spec fn res_from_int(n: int, o: f64) -> bool {
    fin(o) && fval(o) == rnd(n as real) && (n == 0 ==> !neg(o))
}

/// f64 -> integer (`x as iN/uN`): truncate toward zero, saturate, NaN -> 0
pub open spec fn trunc_ok(v: real, n: int) -> bool {
    if v >= (0 as real) { (n as real) <= v && v < ((n + 1) as real) }
    else { ((n - 1) as real) < v && v <= (n as real) }
}
pub open spec fn res_to_int(x: f64, n: int, lo: int, hi: int) -> bool {
    if isnan(x) { n == 0 }
    else if isinf(x) { n == if neg(x) { lo } else { hi } }
    else if fval(x) >= ((hi + 1) as real) { n == hi }
    else if fval(x) <= ((lo - 1) as real) { n == lo }
    else { trunc_ok(fval(x), n) }
}

// ============================================================================ 4a. trusted: Rust follows section 3
// (IEEE 754-2019 §4.3 rounding, §5.4 arithmetic, §5.5.1 sign ops, §5.11 comparisons, §6 infinity/NaN,
//  §7.4 overflow; Rust RFC 3514: f64 ops are IEEE except that NaN bit patterns are unspecified.)

pub uninterp spec fn sqrt_ensures(x: f64, o: f64) -> bool;
pub uninterp spec fn fma_ensures(a: f64, b: f64, c: f64, o: f64) -> bool;
pub uninterp spec fn abs_ensures(x: f64, o: f64) -> bool;

pub assume_specification[ f64::sqrt ](x: f64) -> (o: f64) ensures sqrt_ensures(x, o);
pub assume_specification[ f64::mul_add ](a: f64, b: f64, c: f64) -> (o: f64) ensures fma_ensures(a, b, c, o);
pub assume_specification[ f64::abs ](x: f64) -> (o: f64) ensures abs_ensures(x, o);

// Classification, bits and constants: std defines each by the bit pattern (IEEE 754-2019 §5.7.2,
// §3.4; the constants' bit patterns are fixed by their documented values). NAN only promises a NaN.
pub assume_specification[ f64::is_nan ](x: f64) -> (b: bool) ensures b == isnan(x);
pub assume_specification[ f64::is_infinite ](x: f64) -> (b: bool) ensures b == isinf(x);
pub assume_specification[ f64::is_finite ](x: f64) -> (b: bool) ensures b == fin(x);
pub assume_specification[ f64::is_sign_negative ](x: f64) -> (b: bool) ensures b == neg(x);
pub assume_specification[ f64::is_sign_positive ](x: f64) -> (b: bool) ensures b == !neg(x);
pub assume_specification[ f64::to_bits ](x: f64) -> (b: u64) ensures b == x.to_bits_spec();
pub assume_specification[ f64::INFINITY ] -> (r: f64) ensures r.to_bits_spec() == 0x7ff0_0000_0000_0000u64;
pub assume_specification[ f64::NEG_INFINITY ] -> (r: f64) ensures r.to_bits_spec() == 0xfff0_0000_0000_0000u64;
pub assume_specification[ f64::NAN ] -> (r: f64) ensures isnan(r);
pub assume_specification[ f64::MAX ] -> (r: f64) ensures r.to_bits_spec() == 0x7fef_ffff_ffff_ffffu64;
pub assume_specification[ f64::MIN ] -> (r: f64) ensures r.to_bits_spec() == 0xffef_ffff_ffff_ffffu64;
pub assume_specification[ f64::MIN_POSITIVE ] -> (r: f64) ensures r.to_bits_spec() == 0x0010_0000_0000_0000u64;
pub assume_specification[ f64::EPSILON ] -> (r: f64) ensures r.to_bits_spec() == 0x3cb0_0000_0000_0000u64;
// The mathematical constants in core::f64::consts, each the documented value rounded to nearest.
pub assume_specification[ core::f64::consts::E ] -> (r: f64) ensures r.to_bits_spec() == 0x4005_bf0a_8b14_5769u64;
pub assume_specification[ core::f64::consts::FRAC_1_PI ] -> (r: f64) ensures r.to_bits_spec() == 0x3fd4_5f30_6dc9_c883u64;
pub assume_specification[ core::f64::consts::FRAC_1_SQRT_2 ] -> (r: f64) ensures r.to_bits_spec() == 0x3fe6_a09e_667f_3bcdu64;
pub assume_specification[ core::f64::consts::FRAC_2_PI ] -> (r: f64) ensures r.to_bits_spec() == 0x3fe4_5f30_6dc9_c883u64;
pub assume_specification[ core::f64::consts::FRAC_2_SQRT_PI ] -> (r: f64) ensures r.to_bits_spec() == 0x3ff2_0dd7_5042_9b6du64;
pub assume_specification[ core::f64::consts::FRAC_PI_2 ] -> (r: f64) ensures r.to_bits_spec() == 0x3ff9_21fb_5444_2d18u64;
pub assume_specification[ core::f64::consts::FRAC_PI_3 ] -> (r: f64) ensures r.to_bits_spec() == 0x3ff0_c152_382d_7366u64;
pub assume_specification[ core::f64::consts::FRAC_PI_4 ] -> (r: f64) ensures r.to_bits_spec() == 0x3fe9_21fb_5444_2d18u64;
pub assume_specification[ core::f64::consts::FRAC_PI_6 ] -> (r: f64) ensures r.to_bits_spec() == 0x3fe0_c152_382d_7366u64;
pub assume_specification[ core::f64::consts::FRAC_PI_8 ] -> (r: f64) ensures r.to_bits_spec() == 0x3fd9_21fb_5444_2d18u64;
pub assume_specification[ core::f64::consts::LN_10 ] -> (r: f64) ensures r.to_bits_spec() == 0x4002_6bb1_bbb5_5516u64;
pub assume_specification[ core::f64::consts::LN_2 ] -> (r: f64) ensures r.to_bits_spec() == 0x3fe6_2e42_fefa_39efu64;
pub assume_specification[ core::f64::consts::LOG10_2 ] -> (r: f64) ensures r.to_bits_spec() == 0x3fd3_4413_509f_79ffu64;
pub assume_specification[ core::f64::consts::LOG10_E ] -> (r: f64) ensures r.to_bits_spec() == 0x3fdb_cb7b_1526_e50eu64;
pub assume_specification[ core::f64::consts::LOG2_10 ] -> (r: f64) ensures r.to_bits_spec() == 0x400a_934f_0979_a371u64;
pub assume_specification[ core::f64::consts::LOG2_E ] -> (r: f64) ensures r.to_bits_spec() == 0x3ff7_1547_652b_82feu64;
pub assume_specification[ core::f64::consts::PI ] -> (r: f64) ensures r.to_bits_spec() == 0x4009_21fb_5444_2d18u64;
pub assume_specification[ core::f64::consts::SQRT_2 ] -> (r: f64) ensures r.to_bits_spec() == 0x3ff6_a09e_667f_3bcdu64;
pub assume_specification[ core::f64::consts::TAU ] -> (r: f64) ensures r.to_bits_spec() == 0x4019_21fb_5444_2d18u64;

// Arithmetic on a float reference. std defines `&x op y`, `x op &y`, `&x op &y`, `-&x` and
// `x op= &y` for f64 with its forward_ref macros as the same operation on `*x` (core::internal_macros,
// forward_ref_binop / forward_ref_unop / forward_ref_op_assign). vstd has no spec for these impls and
// one cannot be added outside vstd (orphan rule), so a lift writes the operand as
// `vopt_deref_f64(e)`; erasure maps `vopt_deref_f64(e)` back to `e` wherever it is an operand of
// + - * / % (binary, unary minus or compound assignment). This fn is proved, not trusted: the
// trusted fact is only that std's reference impls equal the value ops (also checked on this
// machine by validate_deref.rs). It takes exactly `&f64`, and the region checks refuse it in a
// crate with its own `Deref<Target = f64>` type (where deref coercion could pick another impl).
pub fn vopt_deref_f64(x: &f64) -> (r: f64)
    ensures r == *x
{
    *x
}


#[verifier::external_body]
pub broadcast proof fn ax_add(x: f64, y: f64, o: f64) requires #[trigger] add_ensures::<f64>(x, y, o) ensures res_add(x, y, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_sub(x: f64, y: f64, o: f64) requires #[trigger] sub_ensures::<f64>(x, y, o) ensures res_sub(x, y, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_mul(x: f64, y: f64, o: f64) requires #[trigger] mul_ensures::<f64>(x, y, o) ensures res_mul(x, y, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_div(x: f64, y: f64, o: f64) requires #[trigger] div_ensures::<f64>(x, y, o) ensures res_div(x, y, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_neg(x: f64, o: f64) requires #[trigger] neg_ensures::<f64>(x, o) ensures res_neg(x, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_abs(x: f64, o: f64) requires #[trigger] abs_ensures(x, o) ensures res_abs(x, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_sqrt(x: f64, o: f64) requires #[trigger] sqrt_ensures(x, o) ensures res_sqrt(x, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_fma(a: f64, b: f64, c: f64, o: f64) requires #[trigger] fma_ensures(a, b, c, o) ensures res_fma(a, b, c, o) {}

#[verifier::external_body]
pub broadcast proof fn ax_eq(x: f64, y: f64, o: bool) requires #[trigger] eq_ensures::<f64>(x, y, o) ensures o == cmp_eq(x, y) {}
#[verifier::external_body]
pub broadcast proof fn ax_ne(x: f64, y: f64, o: bool) requires #[trigger] ne_ensures::<f64>(x, y, o) ensures o == !cmp_eq(x, y) {}
#[verifier::external_body]
pub broadcast proof fn ax_lt(x: f64, y: f64, o: bool) requires #[trigger] lt_ensures::<f64>(x, y, o) ensures o == cmp_lt(x, y) {}
#[verifier::external_body]
pub broadcast proof fn ax_le(x: f64, y: f64, o: bool) requires #[trigger] le_ensures::<f64>(x, y, o) ensures o == cmp_le(x, y) {}
#[verifier::external_body]
pub broadcast proof fn ax_gt(x: f64, y: f64, o: bool) requires #[trigger] gt_ensures::<f64>(x, y, o) ensures o == cmp_lt(y, x) {}
#[verifier::external_body]
pub broadcast proof fn ax_ge(x: f64, y: f64, o: bool) requires #[trigger] ge_ensures::<f64>(x, y, o) ensures o == cmp_le(y, x) {}

#[verifier::external_body]
pub broadcast proof fn ax_from_i64(n: i64, o: f64) requires #[trigger] float_cast_spec::<i64, f64>(n, o) ensures res_from_int(n as int, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_from_i32(n: i32, o: f64) requires #[trigger] float_cast_spec::<i32, f64>(n, o) ensures res_from_int(n as int, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_from_u64(n: u64, o: f64) requires #[trigger] float_cast_spec::<u64, f64>(n, o) ensures res_from_int(n as int, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_from_u32(n: u32, o: f64) requires #[trigger] float_cast_spec::<u32, f64>(n, o) ensures res_from_int(n as int, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_from_usize(n: usize, o: f64) requires #[trigger] float_cast_spec::<usize, f64>(n, o) ensures res_from_int(n as int, o) {}
#[verifier::external_body]
pub broadcast proof fn ax_to_i64(x: f64, n: i64) requires #[trigger] float_cast_spec::<f64, i64>(x, n) ensures res_to_int(x, n as int, i64::MIN as int, i64::MAX as int) {}
#[verifier::external_body]
pub broadcast proof fn ax_to_i32(x: f64, n: i32) requires #[trigger] float_cast_spec::<f64, i32>(x, n) ensures res_to_int(x, n as int, i32::MIN as int, i32::MAX as int) {}
#[verifier::external_body]
pub broadcast proof fn ax_to_u64(x: f64, n: u64) requires #[trigger] float_cast_spec::<f64, u64>(x, n) ensures res_to_int(x, n as int, 0, u64::MAX as int) {}
#[verifier::external_body]
pub broadcast proof fn ax_to_u32(x: f64, n: u32) requires #[trigger] float_cast_spec::<f64, u32>(x, n) ensures res_to_int(x, n as int, 0, u32::MAX as int) {}
#[verifier::external_body]
pub broadcast proof fn ax_to_usize(x: f64, n: usize) requires #[trigger] float_cast_spec::<f64, usize>(x, n) ensures res_to_int(x, n as int, 0, usize::MAX as int) {}

/// `Iterator::sum` over f64 or &f64 items. Rust (core::iter::traits::accum, float_sum_product!)
/// defines it as `iter.fold(-0.0, |a, b| a + b)`: left to right, starting from -0.0 (so the
/// empty sum is -0.0, and a sum of -0.0s stays -0.0). It never panics and consumes every item.
/// vstd specifies `sum` for integers only; these three rules give float sums that meaning.
/// (`product` has no vstd hook yet, so `.product()` on floats is still not verifiable.)
pub open spec fn fsum_seq(s: Seq<f64>) -> f64 { s.fold_left(fneg(0.0f64), |a: f64, b: f64| fadd(a, b)) }

#[verifier::external_body]
pub broadcast proof fn ax_sum_requires(r: Seq<f64>, p: Seq<bool>) ensures #[trigger] <f64 as SumSpec<f64>>::sum_requires(r, p) {}
#[verifier::external_body]
pub broadcast proof fn ax_sum_consumes() ensures #[trigger] <f64 as SumSpec<f64>>::sum_consumes_all() {}
#[verifier::external_body]
pub broadcast proof fn ax_sum(r: Seq<f64>, o: f64) ensures #[trigger] <f64 as SumSpec<f64>>::sum_ensures(r, o) ==> same(o, fsum_seq(r)) {}
#[verifier::external_body]
pub broadcast proof fn ax_sum_ref_requires(r: Seq<&f64>, p: Seq<bool>) ensures #[trigger] <f64 as SumSpec<&f64>>::sum_requires(r, p) {}
#[verifier::external_body]
pub broadcast proof fn ax_sum_ref_consumes() ensures #[trigger] <f64 as SumSpec<&f64>>::sum_consumes_all() {}
#[verifier::external_body]
pub broadcast proof fn ax_sum_ref(r: Seq<&f64>, o: f64) ensures #[trigger] <f64 as SumSpec<&f64>>::sum_ensures(r, o) ==> same(o, fsum_seq(r.unref())) {}

/// `-x` (Verus cannot verify unary minus on floats: vstd gives f64 no negation precondition).
/// Write `vopt_fneg(x)`; erasure turns it back into `-x`.
#[verifier::external_body]
pub fn vopt_fneg(x: f64) -> (o: f64) ensures neg_ensures::<f64>(x, o) { -x }

pub broadcast group group_ieee64 {
    ax_add, ax_sub, ax_mul, ax_div, ax_neg, ax_abs, ax_sqrt, ax_fma,
    auto_add, auto_sub, auto_mul, auto_div, auto_sqrt, auto_fma, auto_neg, auto_cnan, auto_canon,
    ax_eq, ax_ne, ax_lt, ax_le, ax_gt, ax_ge,
    ax_from_i64, ax_from_i32, ax_from_u64, ax_from_u32, ax_from_usize,
    auto_from_i64, auto_from_i32, auto_from_u64, auto_from_u32, auto_from_usize,
    ax_to_i64, ax_to_i32, ax_to_u64, ax_to_u32, ax_to_usize,
    ax_sum_requires, ax_sum_consumes, ax_sum, ax_sum_ref_requires, ax_sum_ref_consumes, ax_sum_ref,
}

// ============================================================================ 4c. trusted: black-box library functions
// Functions this model does not give a mathematical meaning. The only assumption is that each
// is a FUNCTION of its inputs up to NaN payloads: equal inputs (NaNs counted equal) give equal
// outputs (NaNs counted equal). That is all a proof needs when the optimized code calls them on
// the same values as the original (e.g. a reordered sum followed by an unchanged `exp`).
// A proof cannot use what they compute, so code that changes or replaces these calls cannot be
// proved. Tested on this machine by validate_blackbox.rs (NaN payloads, signaling NaNs,
// repeatability). Rust leaves their precision to the platform: the assumption is that the
// original and the optimized code run on the same platform with the same library, and that the
// calls are evaluated at run time. The compiler may evaluate a call on CONSTANT arguments itself,
// with a different result (seen here for f32 `powi(3)`, 1 ulp), so the rule does not cover a call whose
// arguments become constants in one version and not the other.
// Not black boxes (the result depends on which NaN is passed): `copysign` (copies the NaN's sign),
// `hypot` (hypot(inf, NaN) is inf for a quiet NaN, NaN for a signaling one).
// `max`/`min` are not black boxes: their result is given exactly below, as Rust documents it
// (a NaN argument is ignored; for +0 and -0 either may be returned).

pub uninterp spec fn bb_exp(x: f64) -> f64;
/// `x.exp()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fexp(x))`
pub open spec fn fexp(x: f64) -> f64 { canon(bb_exp(canon(x))) }
pub assume_specification[ f64::exp ](x: f64) -> (o: f64) ensures canon(o) == fexp(x);
pub uninterp spec fn bb_exp2(x: f64) -> f64;
/// `x.exp2()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fexp2(x))`
pub open spec fn fexp2(x: f64) -> f64 { canon(bb_exp2(canon(x))) }
pub assume_specification[ f64::exp2 ](x: f64) -> (o: f64) ensures canon(o) == fexp2(x);
pub uninterp spec fn bb_exp_m1(x: f64) -> f64;
/// `x.exp_m1()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fexp_m1(x))`
pub open spec fn fexp_m1(x: f64) -> f64 { canon(bb_exp_m1(canon(x))) }
pub assume_specification[ f64::exp_m1 ](x: f64) -> (o: f64) ensures canon(o) == fexp_m1(x);
pub uninterp spec fn bb_ln(x: f64) -> f64;
/// `x.ln()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fln(x))`
pub open spec fn fln(x: f64) -> f64 { canon(bb_ln(canon(x))) }
pub assume_specification[ f64::ln ](x: f64) -> (o: f64) ensures canon(o) == fln(x);
pub uninterp spec fn bb_log2(x: f64) -> f64;
/// `x.log2()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, flog2(x))`
pub open spec fn flog2(x: f64) -> f64 { canon(bb_log2(canon(x))) }
pub assume_specification[ f64::log2 ](x: f64) -> (o: f64) ensures canon(o) == flog2(x);
pub uninterp spec fn bb_log10(x: f64) -> f64;
/// `x.log10()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, flog10(x))`
pub open spec fn flog10(x: f64) -> f64 { canon(bb_log10(canon(x))) }
pub assume_specification[ f64::log10 ](x: f64) -> (o: f64) ensures canon(o) == flog10(x);
pub uninterp spec fn bb_ln_1p(x: f64) -> f64;
/// `x.ln_1p()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fln_1p(x))`
pub open spec fn fln_1p(x: f64) -> f64 { canon(bb_ln_1p(canon(x))) }
pub assume_specification[ f64::ln_1p ](x: f64) -> (o: f64) ensures canon(o) == fln_1p(x);
pub uninterp spec fn bb_sin(x: f64) -> f64;
/// `x.sin()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fsin(x))`
pub open spec fn fsin(x: f64) -> f64 { canon(bb_sin(canon(x))) }
pub assume_specification[ f64::sin ](x: f64) -> (o: f64) ensures canon(o) == fsin(x);
pub uninterp spec fn bb_cos(x: f64) -> f64;
/// `x.cos()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fcos(x))`
pub open spec fn fcos(x: f64) -> f64 { canon(bb_cos(canon(x))) }
pub assume_specification[ f64::cos ](x: f64) -> (o: f64) ensures canon(o) == fcos(x);
pub uninterp spec fn bb_tan(x: f64) -> f64;
/// `x.tan()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, ftan(x))`
pub open spec fn ftan(x: f64) -> f64 { canon(bb_tan(canon(x))) }
pub assume_specification[ f64::tan ](x: f64) -> (o: f64) ensures canon(o) == ftan(x);
pub uninterp spec fn bb_asin(x: f64) -> f64;
/// `x.asin()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fasin(x))`
pub open spec fn fasin(x: f64) -> f64 { canon(bb_asin(canon(x))) }
pub assume_specification[ f64::asin ](x: f64) -> (o: f64) ensures canon(o) == fasin(x);
pub uninterp spec fn bb_acos(x: f64) -> f64;
/// `x.acos()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, facos(x))`
pub open spec fn facos(x: f64) -> f64 { canon(bb_acos(canon(x))) }
pub assume_specification[ f64::acos ](x: f64) -> (o: f64) ensures canon(o) == facos(x);
pub uninterp spec fn bb_atan(x: f64) -> f64;
/// `x.atan()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fatan(x))`
pub open spec fn fatan(x: f64) -> f64 { canon(bb_atan(canon(x))) }
pub assume_specification[ f64::atan ](x: f64) -> (o: f64) ensures canon(o) == fatan(x);
pub uninterp spec fn bb_sinh(x: f64) -> f64;
/// `x.sinh()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fsinh(x))`
pub open spec fn fsinh(x: f64) -> f64 { canon(bb_sinh(canon(x))) }
pub assume_specification[ f64::sinh ](x: f64) -> (o: f64) ensures canon(o) == fsinh(x);
pub uninterp spec fn bb_cosh(x: f64) -> f64;
/// `x.cosh()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fcosh(x))`
pub open spec fn fcosh(x: f64) -> f64 { canon(bb_cosh(canon(x))) }
pub assume_specification[ f64::cosh ](x: f64) -> (o: f64) ensures canon(o) == fcosh(x);
pub uninterp spec fn bb_tanh(x: f64) -> f64;
/// `x.tanh()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, ftanh(x))`
pub open spec fn ftanh(x: f64) -> f64 { canon(bb_tanh(canon(x))) }
pub assume_specification[ f64::tanh ](x: f64) -> (o: f64) ensures canon(o) == ftanh(x);
pub uninterp spec fn bb_asinh(x: f64) -> f64;
/// `x.asinh()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fasinh(x))`
pub open spec fn fasinh(x: f64) -> f64 { canon(bb_asinh(canon(x))) }
pub assume_specification[ f64::asinh ](x: f64) -> (o: f64) ensures canon(o) == fasinh(x);
pub uninterp spec fn bb_acosh(x: f64) -> f64;
/// `x.acosh()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, facosh(x))`
pub open spec fn facosh(x: f64) -> f64 { canon(bb_acosh(canon(x))) }
pub assume_specification[ f64::acosh ](x: f64) -> (o: f64) ensures canon(o) == facosh(x);
pub uninterp spec fn bb_atanh(x: f64) -> f64;
/// `x.atanh()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fatanh(x))`
pub open spec fn fatanh(x: f64) -> f64 { canon(bb_atanh(canon(x))) }
pub assume_specification[ f64::atanh ](x: f64) -> (o: f64) ensures canon(o) == fatanh(x);
pub uninterp spec fn bb_cbrt(x: f64) -> f64;
/// `x.cbrt()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fcbrt(x))`
pub open spec fn fcbrt(x: f64) -> f64 { canon(bb_cbrt(canon(x))) }
pub assume_specification[ f64::cbrt ](x: f64) -> (o: f64) ensures canon(o) == fcbrt(x);
pub uninterp spec fn bb_recip(x: f64) -> f64;
/// `x.recip()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, frecip(x))`
pub open spec fn frecip(x: f64) -> f64 { canon(bb_recip(canon(x))) }
pub assume_specification[ f64::recip ](x: f64) -> (o: f64) ensures canon(o) == frecip(x);
pub uninterp spec fn bb_floor(x: f64) -> f64;
/// `x.floor()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, ffloor(x))`
pub open spec fn ffloor(x: f64) -> f64 { canon(bb_floor(canon(x))) }
pub assume_specification[ f64::floor ](x: f64) -> (o: f64) ensures canon(o) == ffloor(x);
pub uninterp spec fn bb_ceil(x: f64) -> f64;
/// `x.ceil()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fceil(x))`
pub open spec fn fceil(x: f64) -> f64 { canon(bb_ceil(canon(x))) }
pub assume_specification[ f64::ceil ](x: f64) -> (o: f64) ensures canon(o) == fceil(x);
pub uninterp spec fn bb_round(x: f64) -> f64;
/// `x.round()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fround(x))`
pub open spec fn fround(x: f64) -> f64 { canon(bb_round(canon(x))) }
pub assume_specification[ f64::round ](x: f64) -> (o: f64) ensures canon(o) == fround(x);
pub uninterp spec fn bb_round_ties_even(x: f64) -> f64;
/// `x.round_ties_even()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fround_ties_even(x))`
pub open spec fn fround_ties_even(x: f64) -> f64 { canon(bb_round_ties_even(canon(x))) }
pub assume_specification[ f64::round_ties_even ](x: f64) -> (o: f64) ensures canon(o) == fround_ties_even(x);
pub uninterp spec fn bb_trunc(x: f64) -> f64;
/// `x.trunc()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, ftrunc(x))`
pub open spec fn ftrunc(x: f64) -> f64 { canon(bb_trunc(canon(x))) }
pub assume_specification[ f64::trunc ](x: f64) -> (o: f64) ensures canon(o) == ftrunc(x);
pub uninterp spec fn bb_fract(x: f64) -> f64;
/// `x.fract()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, ffract(x))`
pub open spec fn ffract(x: f64) -> f64 { canon(bb_fract(canon(x))) }
pub assume_specification[ f64::fract ](x: f64) -> (o: f64) ensures canon(o) == ffract(x);
pub uninterp spec fn bb_signum(x: f64) -> f64;
/// `x.signum()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fsignum(x))`
pub open spec fn fsignum(x: f64) -> f64 { canon(bb_signum(canon(x))) }
pub assume_specification[ f64::signum ](x: f64) -> (o: f64) ensures canon(o) == fsignum(x);
pub uninterp spec fn bb_to_degrees(x: f64) -> f64;
/// `x.to_degrees()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fto_degrees(x))`
pub open spec fn fto_degrees(x: f64) -> f64 { canon(bb_to_degrees(canon(x))) }
pub assume_specification[ f64::to_degrees ](x: f64) -> (o: f64) ensures canon(o) == fto_degrees(x);
pub uninterp spec fn bb_to_radians(x: f64) -> f64;
/// `x.to_radians()` as a black box (canonical NaN, like `fadd`): use in contracts as `same(r, fto_radians(x))`
pub open spec fn fto_radians(x: f64) -> f64 { canon(bb_to_radians(canon(x))) }
pub assume_specification[ f64::to_radians ](x: f64) -> (o: f64) ensures canon(o) == fto_radians(x);
pub uninterp spec fn bb_powf(x: f64, y: f64) -> f64;
pub open spec fn fpowf(x: f64, y: f64) -> f64 { canon(bb_powf(canon(x), canon(y))) }
pub assume_specification[ f64::powf ](x: f64, y: f64) -> (o: f64) ensures canon(o) == fpowf(x, y);
pub uninterp spec fn bb_atan2(x: f64, y: f64) -> f64;
pub open spec fn fatan2(x: f64, y: f64) -> f64 { canon(bb_atan2(canon(x), canon(y))) }
pub assume_specification[ f64::atan2 ](x: f64, y: f64) -> (o: f64) ensures canon(o) == fatan2(x, y);
pub uninterp spec fn bb_log(x: f64, y: f64) -> f64;
pub open spec fn flog(x: f64, y: f64) -> f64 { canon(bb_log(canon(x), canon(y))) }
pub assume_specification[ f64::log ](x: f64, y: f64) -> (o: f64) ensures canon(o) == flog(x, y);
pub uninterp spec fn bb_rem_euclid(x: f64, y: f64) -> f64;
pub open spec fn frem_euclid(x: f64, y: f64) -> f64 { canon(bb_rem_euclid(canon(x), canon(y))) }
pub assume_specification[ f64::rem_euclid ](x: f64, y: f64) -> (o: f64) ensures canon(o) == frem_euclid(x, y);
pub uninterp spec fn bb_div_euclid(x: f64, y: f64) -> f64;
pub open spec fn fdiv_euclid(x: f64, y: f64) -> f64 { canon(bb_div_euclid(canon(x), canon(y))) }
pub assume_specification[ f64::div_euclid ](x: f64, y: f64) -> (o: f64) ensures canon(o) == fdiv_euclid(x, y);
pub uninterp spec fn bb_powi(x: f64, n: i32) -> f64;
pub open spec fn fpowi(x: f64, n: i32) -> f64 { canon(bb_powi(canon(x), n)) }
pub assume_specification[ f64::powi ](x: f64, n: i32) -> (o: f64) ensures canon(o) == fpowi(x, n);

/// `x.max(y)` / `x.min(y)`: the larger / smaller; a NaN argument is ignored (both NaN: NaN);
/// equal values (only +0 and -0 differ) may return either argument.
pub open spec fn res_max(x: f64, y: f64, o: f64) -> bool {
    if isnan(x) && isnan(y) { isnan(o) }
    else if isnan(x) { o == y }
    else if isnan(y) { o == x }
    else if cmp_lt(x, y) { o == y }
    else if cmp_lt(y, x) { o == x }
    else { o == x || o == y }
}
pub open spec fn res_min(x: f64, y: f64, o: f64) -> bool {
    if isnan(x) && isnan(y) { isnan(o) }
    else if isnan(x) { o == y }
    else if isnan(y) { o == x }
    else if cmp_lt(x, y) { o == x }
    else if cmp_lt(y, x) { o == y }
    else { o == x || o == y }
}
pub assume_specification[ f64::max ](x: f64, y: f64) -> (o: f64) ensures res_max(x, y, o);
pub assume_specification[ f64::min ](x: f64, y: f64) -> (o: f64) ensures res_min(x, y, o);

// ============================================================================ 4b. trusted: facts about binary64 numbers
// Pure mathematics about the finite set of f64 values (no hardware involved).

/// every 64-bit pattern is some f64
#[verifier::external_body]
pub proof fn ax_bits_onto(b: u64) -> (f: f64) ensures f.to_bits_spec() == b { unimplemented!() }

/// every real below the overflow threshold has a round-to-nearest-even float
#[verifier::external_body]
pub proof fn ax_rne_exists(r: real) -> (f: f64) requires rabs(r) < OVF() ensures rne(r, f) { unimplemented!() }

#[verifier::external_body]
pub proof fn ax_rne_sqrt_exists(v: real) -> (f: f64) requires (0 as real) <= v, v <= MAXF() ensures rne_sqrt(v, f) { unimplemented!() }

/// ties-to-even picks a single value
#[verifier::external_body]
pub proof fn ax_rne_unique(r: real, f: f64, g: f64) requires rne(r, f), rne(r, g) ensures fval(f) == fval(g) {}

#[verifier::external_body]
pub proof fn ax_rne_sqrt_unique(v: real, f: f64, g: f64) requires rne_sqrt(v, f), rne_sqrt(v, g) ensures fval(f) == fval(g) {}

/// spacing: some float is within u/(1+u) relative (normal range) or 2^-1075 absolute (subnormal range)
#[verifier::external_body]
pub proof fn ax_spacing(r: real) -> (g: f64)
    requires rabs(r) < OVF(),
    ensures fin(g),
        rabs(r) >= TINY() ==> rabs(fval(g) - r) <= UT() * rabs(r),
        rabs(fval(g) - r) <= ETA() || rabs(r) >= TINY(),
{ unimplemented!() }

/// every multiple of 2^-1074 up to 2^-1021 in size is a float
#[verifier::external_body]
pub proof fn ax_grid_repr(k: int) -> (g: f64)
    requires -0x20_0000_0000_0000 <= k <= 0x20_0000_0000_0000,
    ensures fin(g), fval(g) == (k as real) * p2(-1074),
{ unimplemented!() }

/// every float is a multiple of 2^-1074
#[verifier::external_body]
pub proof fn ax_on_grid(x: f64) -> (k: int) requires fin(x) ensures fval(x) == (k as real) * p2(-1074) { unimplemented!() }

/// every integer up to 2^53 in size is a float
#[verifier::external_body]
pub proof fn ax_int_repr(n: int) -> (g: f64)
    requires -0x20_0000_0000_0000 <= n <= 0x20_0000_0000_0000,
    ensures fin(g), fval(g) == (n as real),
{ unimplemented!() }

/// TwoSum (Knuth): s = a+b, bb = s-a, e = (a-(s-bb)) + (b-bb) gives s + e == a + b exactly
#[verifier::external_body]
pub proof fn ax_two_sum(a: f64, b: f64)
    requires fin(a), fin(b), rabs(fval(a)) <= MAXF() / (4 as real), rabs(fval(b)) <= MAXF() / (4 as real),
    ensures ({
        let s = fadd(a, b);
        let bb = fsub(s, a);
        let e = fadd(fsub(a, fsub(s, bb)), fsub(b, bb));
        fin(s) && fin(bb) && fin(fsub(s, bb)) && fin(fsub(a, fsub(s, bb))) && fin(fsub(b, bb)) && fin(e)
            && fval(s) + fval(e) == fval(a) + fval(b)
    }),
{}

/// a finite float is determined by its value and sign
#[verifier::external_body]
pub proof fn ax_val_eq(a: f64, b: f64) requires fin(a), fin(b), fval(a) == fval(b), neg(a) == neg(b) ensures a == b {}

#[verifier::external_body]
pub proof fn ax_fin_bound(x: f64) requires fin(x) ensures rabs(fval(x)) <= MAXF() {}

/// doubling a float is exact unless it overflows
#[verifier::external_body]
pub proof fn ax_double(x: f64) -> (g: f64)
    requires fin(x), rabs((2 as real) * fval(x)) <= MAXF(),
    ensures fin(g), fval(g) == (2 as real) * fval(x),
{ unimplemented!() }

/// Sterbenz: y/2 <= x <= 2y  ==>  x - y is a float
#[verifier::external_body]
pub proof fn ax_sterbenz(x: f64, y: f64) -> (g: f64)
    requires fin(x), fin(y), (0 as real) <= fval(y), fval(y) <= (2 as real) * fval(x), fval(x) <= (2 as real) * fval(y),
    ensures fin(g), fval(g) == fval(x) - fval(y),
{ unimplemented!() }

// ============================================================================ 5. derived (proved)

// ---------------------------------------------------------------- constants

pub proof fn lemma_pow2_pos(n: nat)
    ensures pow2(n) >= 1,
    decreases n,
{
    if n > 0 { lemma_pow2_pos((n - 1) as nat); }
}

pub proof fn lemma_pow2_add(a: nat, b: nat)
    ensures pow2(a + b) == pow2(a) * pow2(b),
    decreases a,
{
    if a > 0 {
        let a1 = (a - 1) as nat;
        lemma_pow2_add(a1, b);
        assert((a1 + b) as nat + 1 == a + b);
        assert(pow2(a + b) == 2 * pow2((a1 + b) as nat));
        assert(pow2(a) == 2 * pow2(a1));
        let (x, y) = (pow2(a1), pow2(b));
        assert(2 * (x * y) == (2 * x) * y) by (nonlinear_arith);
    } else {
        assert(a + b == b);
        assert(1 * pow2(b) == pow2(b)) by (nonlinear_arith);
    }
}

pub proof fn lemma_p2_pos(e: int)
    ensures p2(e) > (0 as real),
{
    if e >= 0 { lemma_pow2_pos(e as nat); } else {
        lemma_pow2_pos((-e) as nat);
        let q = pow2((-e) as nat);
        assert((1 as real) / (q as real) > (0 as real)) by (nonlinear_arith) requires q >= 1;
    }
}

pub proof fn lemma_u()
    ensures (0 as real) < U(), (9007199254740992 as real) * U() == (1 as real), U() <= (1 as real) / (1024 as real),
{
    reveal(U);
}

pub proof fn lemma_consts()
    ensures
        (0 as real) < ETA(), ETA() <= (1 as real),
        (0 as real) < TINY(), TINY() == (0x10_0000_0000_0000 as real) * p2(-1074), ETA() * (2 as real) == p2(-1074),
        MAXF() >= (9007199254740991 as real), MAXF() < OVF(), MAXF() >= (0x1_0000_0000_0000_0000 as real), (0 as real) < p2(-1074),
        (0 as real) < U(), U() <= (1 as real) / (1024 as real), (9007199254740992 as real) * U() == (1 as real),
        (0 as real) < UT(), UT() <= U(), UT() == U() / ((1 as real) + U()),
{
    lemma_pow2_pos(1075); lemma_pow2_pos(1074); lemma_pow2_pos(1022); lemma_pow2_pos(971); lemma_pow2_pos(970);
    let (a75, a74, a22) = (pow2(1075), pow2(1074), pow2(1022));
    assert(ETA() == (1 as real) / (a75 as real));
    assert((1 as real) / (a75 as real) <= (1 as real)) by (nonlinear_arith) requires a75 >= 1;
    assert((1 as real) / (a75 as real) > (0 as real)) by (nonlinear_arith) requires a75 >= 1;
    assert(pow2(1075) == 2 * pow2(1074));
    assert(((1 as real) / (a75 as real)) * (2 as real) == (1 as real) / (a74 as real)) by (nonlinear_arith) requires a75 == 2 * a74, a74 >= 1;
    lemma_pow2_add(52, 1022);
    assert(pow2(52) == 0x10_0000_0000_0000nat) by (compute_only);
    assert((1 as real) / (a22 as real) == (0x10_0000_0000_0000 as real) * ((1 as real) / (a74 as real))) by (nonlinear_arith)
        requires a74 == 0x10_0000_0000_0000 * a22, a22 >= 1;
    assert((1 as real) / (a22 as real) > (0 as real)) by (nonlinear_arith) requires a22 >= 1;
    assert((1 as real) / (a74 as real) > (0 as real)) by (nonlinear_arith) requires a74 >= 1;
    // MAXF = 2^1024 - 2^971 < 2^1024 - 2^970 = OVF
    let (m71, m70) = (pow2(971), pow2(970));
    lemma_pow2_add(53, 971);
    assert(pow2(53) == 0x20_0000_0000_0000nat) by (compute_only);
    assert(pow2(971) == 2 * pow2(970));
    assert(MAXF() == (9007199254740991 as real) * (m71 as real));
    assert(OVF() == (pow2(1024) as real) - (m70 as real));
    assert((9007199254740991 as real) * (m71 as real) < (pow2(1024) as real) - (m70 as real)) by (nonlinear_arith)
        requires pow2(1024) == 0x20_0000_0000_0000 * m71, m71 == 2 * m70, m70 >= 1;
    assert((9007199254740991 as real) * (m71 as real) >= (9007199254740991 as real)) by (nonlinear_arith) requires m71 >= 1;
    lemma_pow2_add(64, 907); lemma_pow2_pos(907);
    assert(pow2(64) == 0x1_0000_0000_0000_0000nat) by (compute_only);
    assert((9007199254740991 as real) * (m71 as real) >= (0x1_0000_0000_0000_0000 as real)) by (nonlinear_arith)
        requires m71 == 0x1_0000_0000_0000_0000 * pow2(907), pow2(907) >= 1;
    lemma_u();
    reveal(UT);
    assert(U() / ((1 as real) + U()) <= U()) by (nonlinear_arith) requires (0 as real) < U();
    assert(U() / ((1 as real) + U()) > (0 as real)) by (nonlinear_arith) requires (0 as real) < U();
}

// ---------------------------------------------------------------- sign and value

pub proof fn lemma_fval_sign(x: f64)
    ensures fval(x) != (0 as real) ==> (neg(x) <==> fval(x) < (0 as real)),
{
    reveal(fval);
    let e = fbits_exp(x);
    let m = fbits_man(x);
    lemma_p2_pos(-1074); lemma_p2_pos(e - 1075);
    assert(m >= 0);
    assert((m as real) * p2(-1074) >= (0 as real)) by (nonlinear_arith) requires m >= 0, p2(-1074) > (0 as real);
    assert(((m + 0x10_0000_0000_0000) as real) * p2(e - 1075) >= (0 as real)) by (nonlinear_arith) requires m >= 0, p2(e - 1075) > (0 as real);
}

/// the float with the sign bit flipped
pub open spec fn flip(x: f64) -> f64 { choose|g: f64| g.to_bits_spec() == x.to_bits_spec() ^ SIGN }

pub proof fn lemma_flip(x: f64)
    ensures
        flip(x).to_bits_spec() == x.to_bits_spec() ^ SIGN,
        fin(flip(x)) == fin(x), isnan(flip(x)) == isnan(x), isinf(flip(x)) == isinf(x),
        neg(flip(x)) == !neg(x), even(flip(x)) == even(x), fval(flip(x)) == -fval(x),
        flip(flip(x)) == x,
{
    let g0 = ax_bits_onto(x.to_bits_spec() ^ SIGN);
    let g = flip(x);
    let (a, b) = (x.to_bits_spec(), g.to_bits_spec());
    assert(b == a ^ 0x8000_0000_0000_0000u64);
    assert((b >> 52u64) & 0x7ffu64 == (a >> 52u64) & 0x7ffu64) by (bit_vector) requires b == a ^ 0x8000_0000_0000_0000u64;
    assert(b & 0xF_FFFF_FFFF_FFFFu64 == a & 0xF_FFFF_FFFF_FFFFu64) by (bit_vector) requires b == a ^ 0x8000_0000_0000_0000u64;
    assert((b >= 0x8000_0000_0000_0000u64) == !(a >= 0x8000_0000_0000_0000u64)) by (bit_vector) requires b == a ^ 0x8000_0000_0000_0000u64;
    assert((if b >= 0x8000_0000_0000_0000u64 { (b - 0x8000_0000_0000_0000u64) as u64 } else { b })
        == (if a >= 0x8000_0000_0000_0000u64 { (a - 0x8000_0000_0000_0000u64) as u64 } else { a })) by (bit_vector)
        requires b == a ^ 0x8000_0000_0000_0000u64;
    reveal(fval);
    let h = flip(g);
    let _ = ax_bits_onto(b ^ SIGN);
    assert(h.to_bits_spec() == b ^ 0x8000_0000_0000_0000u64);
    assert(b ^ 0x8000_0000_0000_0000u64 == a) by (bit_vector) requires b == a ^ 0x8000_0000_0000_0000u64;
}

/// a finite float is determined by value and sign; a nonzero value fixes the sign
pub proof fn lemma_val_eq(a: f64, b: f64)
    requires fin(a), fin(b), fval(a) == fval(b), fval(a) != (0 as real) || neg(a) == neg(b),
    ensures a == b,
{
    lemma_fval_sign(a); lemma_fval_sign(b);
    ax_val_eq(a, b);
}

pub proof fn lemma_fin_bound(x: f64) requires fin(x) ensures rabs(fval(x)) <= MAXF() { ax_fin_bound(x); }

// ---------------------------------------------------------------- rounding

/// a representable value rounds to itself
pub proof fn lemma_rnd_repr(z: f64)
    requires fin(z),
    ensures rne(fval(z), z), rnd(fval(z)) == fval(z),
{
    let r = fval(z);
    assert forall|g: f64| #[trigger] nearest(r, g) && fval(g) != fval(z) implies even(z) by {
        assert(rabs(fval(g) - r) <= rabs(fval(z) - r));
    }
    assert(rne(r, z));
    let f = choose|f: f64| rne(r, f);
    ax_rne_unique(r, f, z);
}

/// rnd(r) is the value of a finite float, at most MAXF in size
pub proof fn lemma_rnd_fin(r: real) -> (f: f64)
    requires rabs(r) < OVF(),
    ensures rne(r, f), fin(f), fval(f) == rnd(r), rabs(rnd(r)) <= MAXF(),
{
    let f = ax_rne_exists(r);
    let c = choose|c: f64| rne(r, c);
    ax_rne_unique(r, f, c);
    ax_fin_bound(f);
    f
}

/// rounding error: tight relative bound in the normal range, 2^-1075 absolute below it
pub proof fn lemma_rnd_err(r: real)
    requires rabs(r) < OVF(),
    ensures
        rabs(rnd(r) - r) <= UT() * rabs(r) + ETA(),
        rabs(rnd(r) - r) <= U() * rabs(r) + ETA(),
        rabs(r) >= TINY() ==> rabs(rnd(r) - r) <= UT() * rabs(r),
        rabs(r) >= TINY() ==> rabs(rnd(r) - r) <= U() * rabs(r),
{
    let f = lemma_rnd_fin(r);
    let g = ax_spacing(r);
    assert(rabs(fval(f) - r) <= rabs(fval(g) - r));
    lemma_consts();
    assert(UT() * rabs(r) <= U() * rabs(r)) by (nonlinear_arith) requires UT() <= U();
    assert(UT() * rabs(r) >= (0 as real)) by (nonlinear_arith) requires UT() > (0 as real);
}

/// sums and differences of floats need no absolute term (small ones are exact)
pub proof fn lemma_rnd_err_sum(x: f64, y: f64, r: real)
    requires fin(x), fin(y), r == fval(x) + fval(y) || r == fval(x) - fval(y), rabs(r) < OVF(),
    ensures rabs(rnd(r) - r) <= UT() * rabs(r), rabs(rnd(r) - r) <= U() * rabs(r),
{
    lemma_consts();
    lemma_rnd_err(r);
    if rabs(r) < TINY() {
        let kx = ax_on_grid(x);
        let ky = ax_on_grid(y);
        let k = if r == fval(x) + fval(y) { kx + ky } else { kx - ky };
        let q = p2(-1074);
        assert(r == (k as real) * q) by (nonlinear_arith)
            requires fval(x) == (kx as real) * q, fval(y) == (ky as real) * q,
                k == (if r == fval(x) + fval(y) { kx + ky } else { kx - ky }),
                r == fval(x) + fval(y) || r == fval(x) - fval(y);
        assert(-0x20_0000_0000_0000 <= k <= 0x20_0000_0000_0000) by (nonlinear_arith)
            requires r == (k as real) * q, rabs(r) < TINY(), TINY() == (0x10_0000_0000_0000 as real) * q, q > (0 as real);
        let g = ax_grid_repr(k);
        lemma_rnd_repr(g);
        assert(rabs(rnd(r) - r) == (0 as real));
        assert(UT() * rabs(r) >= (0 as real)) by (nonlinear_arith) requires UT() > (0 as real);
    }
    assert(UT() * rabs(r) <= U() * rabs(r)) by (nonlinear_arith) requires UT() <= U();
}

/// rounding is monotone
pub proof fn lemma_rnd_mono(r1: real, r2: real)
    requires r1 <= r2, rabs(r1) < OVF(), rabs(r2) < OVF(),
    ensures rnd(r1) <= rnd(r2),
{
    if r1 < r2 {
        let f1 = lemma_rnd_fin(r1);
        let f2 = lemma_rnd_fin(r2);
        assert(rabs(fval(f1) - r1) <= rabs(fval(f2) - r1));
        assert(rabs(fval(f2) - r2) <= rabs(fval(f1) - r2));
    }
}

/// rounding is symmetric
pub proof fn lemma_rnd_neg(r: real)
    requires rabs(r) < OVF(),
    ensures rnd(-r) == -rnd(r),
{
    let f = lemma_rnd_fin(r);
    let g = flip(f);
    lemma_flip(f);
    assert forall|h: f64| fin(h) implies rabs(fval(g) - (-r)) <= rabs(#[trigger] fval(h) - (-r)) by {
        lemma_flip(h);
        assert(fin(flip(h)));
        assert(rabs(fval(f) - r) <= rabs(fval(flip(h)) - r));
    }
    assert forall|h: f64| #[trigger] nearest(-r, h) && fval(h) != fval(g) implies even(g) by {
        lemma_flip(h);
        let h2 = flip(h);
        assert forall|k: f64| fin(k) implies rabs(fval(h2) - r) <= rabs(#[trigger] fval(k) - r) by {
            lemma_flip(k);
            assert(fin(flip(k)));
            assert(rabs(fval(h) - (-r)) <= rabs(fval(flip(k)) - (-r)));
        }
        assert(nearest(r, h2));
        assert(fval(h2) != fval(f));
    }
    let nr = -r;
    assert(rne(nr, g));
    let c = choose|c: f64| rne(nr, c);
    ax_rne_unique(nr, g, c);
}

// ---------------------------------------------------------------- exactness rules

pub proof fn lemma_rnd_exact(g: f64, r: real) requires fin(g), fval(g) == r ensures rnd(r) == r { lemma_rnd_repr(g); }

/// Sterbenz: y/2 <= x <= 2y  ==>  x - y is computed exactly
pub proof fn lemma_sterbenz(x: f64, y: f64)
    requires fin(x), fin(y), (0 as real) <= fval(y), fval(y) <= (2 as real) * fval(x), fval(x) <= (2 as real) * fval(y),
    ensures rnd(fval(x) - fval(y)) == fval(x) - fval(y),
{ let g = ax_sterbenz(x, y); lemma_rnd_repr(g); }

/// doubling is exact unless it overflows
pub proof fn lemma_rnd_double(x: f64)
    requires fin(x), rabs((2 as real) * fval(x)) <= MAXF(),
    ensures rnd((2 as real) * fval(x)) == (2 as real) * fval(x),
{ let g = ax_double(x); lemma_rnd_repr(g); }

/// integers up to 2^53 are exact
pub proof fn lemma_rnd_int(n: int)
    requires -0x20_0000_0000_0000 <= n <= 0x20_0000_0000_0000,
    ensures rnd(n as real) == (n as real),
{ let g = ax_int_repr(n); lemma_rnd_repr(g); }

// ---------------------------------------------------------------- per-operation lemmas (finite, no overflow)

pub proof fn lemma_add(x: f64, y: f64, o: f64)
    requires add_ensures::<f64>(x, y, o), fin(x), fin(y), rabs(fval(x) + fval(y)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(x) + fval(y)),
{ ax_add(x, y, o); lemma_consts(); }

pub proof fn lemma_sub(x: f64, y: f64, o: f64)
    requires sub_ensures::<f64>(x, y, o), fin(x), fin(y), rabs(fval(x) - fval(y)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(x) - fval(y)),
{ ax_sub(x, y, o); lemma_consts(); }

pub proof fn lemma_mul(x: f64, y: f64, o: f64)
    requires mul_ensures::<f64>(x, y, o), fin(x), fin(y), rabs(fval(x) * fval(y)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(x) * fval(y)),
{ ax_mul(x, y, o); lemma_consts(); }

pub proof fn lemma_div(x: f64, y: f64, o: f64)
    requires div_ensures::<f64>(x, y, o), fin(x), fin(y), fval(y) != (0 as real), rabs(fval(x) / fval(y)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(x) / fval(y)),
{ ax_div(x, y, o); lemma_consts(); }

pub proof fn lemma_fma(a: f64, b: f64, c: f64, o: f64)
    requires fma_ensures(a, b, c, o), fin(a), fin(b), fin(c), rabs(fval(a) * fval(b) + fval(c)) <= MAXF(),
    ensures fin(o), fval(o) == rnd(fval(a) * fval(b) + fval(c)),
{ ax_fma(a, b, c, o); lemma_consts(); }

pub proof fn lemma_sqrt(x: f64, o: f64)
    requires sqrt_ensures(x, o), fin(x), fval(x) >= (0 as real),
    ensures fin(o), fval(o) >= (0 as real), fval(x) > (0 as real) ==> fval(o) == rnd_sqrt(fval(x)),
{
    ax_sqrt(x, o);
    lemma_fval_sign(o);
    if is_zero(x) { } else { lemma_fval_sign(x); }
}

// ---------------------------------------------------------------- existence and uniqueness of results

pub proof fn lemma_bits_eq(a: f64, b: f64) requires a.to_bits_spec() == b.to_bits_spec() ensures a == b {}

pub proof fn lemma_some_nan() -> (o: f64) ensures isnan(o) {
    let o = ax_bits_onto(0x7ff8_0000_0000_0000u64);
    o
}

pub proof fn lemma_some_inf(s: bool) -> (o: f64) ensures inf_res(o, s) {
    ax_bits_onto(if s { 0xfff0_0000_0000_0000u64 } else { 0x7ff0_0000_0000_0000u64 })
}

pub proof fn lemma_some_zero(s: bool) -> (o: f64) ensures is_zero(o), neg(o) == s {
    let o = ax_bits_onto(if s { SIGN } else { 0u64 });
    lemma_fields_zero(o);
    o
}

pub proof fn lemma_fields_zero(o: f64)
    requires o.to_bits_spec() == 0u64 || o.to_bits_spec() == SIGN,
    ensures fin(o), fval(o) == (0 as real),
{
    reveal(fval);
    let b = o.to_bits_spec();
    assert((b >> 52u64) & 0x7ffu64 == 0u64 && b & 0xF_FFFF_FFFF_FFFFu64 == 0u64) by (bit_vector)
        requires b == 0u64 || b == 0x8000_0000_0000_0000u64;
}

pub proof fn lemma_inf_unique(a: f64, b: f64)
    requires isinf(a), isinf(b), neg(a) == neg(b),
    ensures a == b,
{}

pub proof fn lemma_rounded_exists(r: real, z: bool) -> (o: f64)
    ensures rounded(r, z, o),
{
    if rabs(r) >= OVF() { lemma_some_inf(r < (0 as real)) } else {
        let f = lemma_rnd_fin(r);
        if fval(f) == (0 as real) && neg(f) != z { lemma_flip(f); flip(f) } else { f }
    }
}


// ---------------------------------------------------------------- exact spec functions
// fadd(x, y) is THE IEEE sum, with any NaN replaced by cnan(). State bit-exact contracts as
//     ensures same(r, fadd(fmul(a, b), c))
// With `broadcast use group_ieee64;` Verus links every float operation in the code to these
// functions automatically (also inside nested expressions like `(a + b) / 2.0`).

pub open spec fn radd(x: f64, y: f64) -> f64 { choose|o: f64| res_add(x, y, o) }
pub open spec fn rsub(x: f64, y: f64) -> f64 { choose|o: f64| res_sub(x, y, o) }
pub open spec fn rmul(x: f64, y: f64) -> f64 { choose|o: f64| res_mul(x, y, o) }
pub open spec fn rdiv(x: f64, y: f64) -> f64 { choose|o: f64| res_div(x, y, o) }
pub open spec fn rsqrt(x: f64) -> f64 { choose|o: f64| res_sqrt(x, o) }
pub open spec fn rfma(a: f64, b: f64, c: f64) -> f64 { choose|o: f64| res_fma(a, b, c, o) }

pub open spec fn fadd(x: f64, y: f64) -> f64 { canon(radd(canon(x), canon(y))) }
pub open spec fn fsub(x: f64, y: f64) -> f64 { canon(rsub(canon(x), canon(y))) }
pub open spec fn fmul(x: f64, y: f64) -> f64 { canon(rmul(canon(x), canon(y))) }
pub open spec fn fdiv(x: f64, y: f64) -> f64 { canon(rdiv(canon(x), canon(y))) }
pub open spec fn fsqrt(x: f64) -> f64 { canon(rsqrt(canon(x))) }
pub open spec fn ffma(a: f64, b: f64, c: f64) -> f64 { canon(rfma(canon(a), canon(b), canon(c))) }
pub open spec fn fneg(x: f64) -> f64 { canon(flip(x)) }

pub proof fn lemma_cnan() ensures isnan(cnan()) {
    let _ = ax_bits_onto(0x7ff8_0000_0000_0000u64);
}
pub broadcast proof fn auto_cnan() ensures #[trigger] isnan(cnan()) { lemma_cnan(); }

pub broadcast proof fn auto_canon(x: f64) ensures #[trigger] canon(canon(x)) == canon(x) { lemma_cnan(); }

pub proof fn lemma_canon_fin(x: f64) requires !isnan(x) ensures canon(x) == x {}

pub proof fn lemma_same_by(a: f64, b: f64)
    requires
        (isnan(a) && isnan(b))
        || (isinf(a) && isinf(b) && neg(a) == neg(b))
        || (fin(a) && fin(b) && fval(a) == fval(b) && (fval(a) == (0 as real) ==> neg(a) == neg(b))),
    ensures same(a, b), same_raw(a, b),
{
    if fin(a) && fin(b) && !isnan(a) { lemma_val_eq(a, b); }
}

pub proof fn lemma_same_refl(a: f64) ensures same(a, a) {}
pub proof fn lemma_same_trans(a: f64, b: f64, c: f64) requires same(a, b), same(b, c) ensures same(a, c) {}

pub proof fn lemma_res_add_exists(x: f64, y: f64) ensures res_add(x, y, radd(x, y)) {
    let r = fval(x) + fval(y);
    let w = if isnan(x) || isnan(y) || (isinf(x) && isinf(y) && neg(x) != neg(y)) { lemma_some_nan() }
        else if isinf(x) { lemma_some_inf(neg(x)) } else if isinf(y) { lemma_some_inf(neg(y)) }
        else { lemma_rounded_exists(r, if r == (0 as real) { neg(x) && neg(y) } else { r < (0 as real) }) };
    assert(res_add(x, y, w));
}
pub proof fn lemma_res_sub_exists(x: f64, y: f64) ensures res_sub(x, y, rsub(x, y)) {
    let r = fval(x) - fval(y);
    let w = if isnan(x) || isnan(y) || (isinf(x) && isinf(y) && neg(x) == neg(y)) { lemma_some_nan() }
        else if isinf(x) { lemma_some_inf(neg(x)) } else if isinf(y) { lemma_some_inf(!neg(y)) }
        else { lemma_rounded_exists(r, if r == (0 as real) { neg(x) && !neg(y) } else { r < (0 as real) }) };
    assert(res_sub(x, y, w));
}
pub proof fn lemma_res_mul_exists(x: f64, y: f64) ensures res_mul(x, y, rmul(x, y)) {
    let s = neg(x) != neg(y);
    let w = if isnan(x) || isnan(y) || (isinf(x) && is_zero(y)) || (isinf(y) && is_zero(x)) { lemma_some_nan() }
        else if isinf(x) || isinf(y) { lemma_some_inf(s) } else { lemma_rounded_exists(fval(x) * fval(y), s) };
    assert(res_mul(x, y, w));
}
pub proof fn lemma_res_div_exists(x: f64, y: f64) ensures res_div(x, y, rdiv(x, y)) {
    let s = neg(x) != neg(y);
    let w = if isnan(x) || isnan(y) || (isinf(x) && isinf(y)) || (is_zero(x) && is_zero(y)) { lemma_some_nan() }
        else if isinf(x) { lemma_some_inf(s) } else if isinf(y) { lemma_some_zero(s) }
        else if is_zero(y) { lemma_some_inf(s) } else { lemma_rounded_exists(fval(x) / fval(y), s) };
    assert(res_div(x, y, w));
}
pub proof fn lemma_res_fma_exists(a: f64, b: f64, c: f64) ensures res_fma(a, b, c, rfma(a, b, c)) {
    let s = neg(a) != neg(b);
    let p = fval(a) * fval(b);
    let r = p + fval(c);
    let w = if isnan(a) || isnan(b) || isnan(c) || (isinf(a) && is_zero(b)) || (isinf(b) && is_zero(a)) { lemma_some_nan() }
        else if isinf(a) || isinf(b) { if isinf(c) && neg(c) != s { lemma_some_nan() } else { lemma_some_inf(s) } }
        else if isinf(c) { lemma_some_inf(neg(c)) }
        else { lemma_rounded_exists(r, if r == (0 as real) { p == (0 as real) && fval(c) == (0 as real) && s && neg(c) } else { r < (0 as real) }) };
    assert(res_fma(a, b, c, w));
}
pub proof fn lemma_res_sqrt_exists(x: f64) ensures res_sqrt(x, rsqrt(x)) {
    if isnan(x) || (neg(x) && !is_zero(x)) { let w = lemma_some_nan(); assert(res_sqrt(x, w)); }
    else if is_zero(x) || isinf(x) { assert(res_sqrt(x, x)); }
    else {
        lemma_fval_sign(x); ax_fin_bound(x);
        let v = fval(x);
        let f = ax_rne_sqrt_exists(v);
        let c = choose|c: f64| rne_sqrt(v, c);
        ax_rne_sqrt_unique(v, f, c);
        lemma_fval_sign(f);
        let w = if neg(f) { lemma_flip(f); flip(f) } else { f };
        assert(res_sqrt(x, w));
    }
}

/// any result of x op y is, after canon, the exact spec function
pub proof fn lemma_fadd(x: f64, y: f64, o: f64) requires res_add(x, y, o) ensures canon(o) == fadd(x, y), same(o, fadd(x, y)) {
    lemma_cnan();
    let (a, b) = (canon(x), canon(y));
    assert(res_add(a, b, o));
    lemma_res_add_exists(a, b); lemma_same_by(o, radd(a, b));
}
pub proof fn lemma_fsub(x: f64, y: f64, o: f64) requires res_sub(x, y, o) ensures canon(o) == fsub(x, y), same(o, fsub(x, y)) {
    lemma_cnan();
    let (a, b) = (canon(x), canon(y));
    assert(res_sub(a, b, o));
    lemma_res_sub_exists(a, b); lemma_same_by(o, rsub(a, b));
}
pub proof fn lemma_fmul(x: f64, y: f64, o: f64) requires res_mul(x, y, o) ensures canon(o) == fmul(x, y), same(o, fmul(x, y)) {
    lemma_cnan();
    let (a, b) = (canon(x), canon(y));
    assert(res_mul(a, b, o));
    lemma_res_mul_exists(a, b); lemma_same_by(o, rmul(a, b));
}
pub proof fn lemma_fdiv(x: f64, y: f64, o: f64) requires res_div(x, y, o) ensures canon(o) == fdiv(x, y), same(o, fdiv(x, y)) {
    lemma_cnan();
    let (a, b) = (canon(x), canon(y));
    assert(res_div(a, b, o));
    lemma_res_div_exists(a, b); lemma_same_by(o, rdiv(a, b));
}
pub proof fn lemma_ffma(a: f64, b: f64, c: f64, o: f64) requires res_fma(a, b, c, o) ensures canon(o) == ffma(a, b, c), same(o, ffma(a, b, c)) {
    lemma_cnan();
    let (p, q, r) = (canon(a), canon(b), canon(c));
    assert(res_fma(p, q, r, o));
    lemma_res_fma_exists(p, q, r); lemma_same_by(o, rfma(p, q, r));
}
pub proof fn lemma_fsqrt(x: f64, o: f64) requires res_sqrt(x, o) ensures canon(o) == fsqrt(x), same(o, fsqrt(x)) {
    lemma_cnan();
    let a = canon(x);
    assert(res_sqrt(a, o));
    lemma_res_sqrt_exists(a);
    let w = rsqrt(a);
    if !isnan(a) && !is_zero(a) && !neg(a) && !isinf(a) {
        let v = fval(a);
        let c = choose|c: f64| rne_sqrt(v, c);
        lemma_fval_sign(o); lemma_fval_sign(w);
    }
    lemma_same_by(o, w);
}
pub proof fn lemma_fneg(x: f64, o: f64) requires res_neg(x, o) ensures canon(o) == fneg(x), same(o, fneg(x)) {
    lemma_flip(x);
    lemma_bits_eq(o, flip(x));
    lemma_cnan();
}

// the same, applied automatically to every float operation in the code
pub broadcast proof fn auto_add(x: f64, y: f64, o: f64) requires #[trigger] add_ensures::<f64>(x, y, o) ensures canon(o) == fadd(x, y) { ax_add(x, y, o); lemma_fadd(x, y, o); }
pub broadcast proof fn auto_sub(x: f64, y: f64, o: f64) requires #[trigger] sub_ensures::<f64>(x, y, o) ensures canon(o) == fsub(x, y) { ax_sub(x, y, o); lemma_fsub(x, y, o); }
pub broadcast proof fn auto_mul(x: f64, y: f64, o: f64) requires #[trigger] mul_ensures::<f64>(x, y, o) ensures canon(o) == fmul(x, y) { ax_mul(x, y, o); lemma_fmul(x, y, o); }
pub broadcast proof fn auto_div(x: f64, y: f64, o: f64) requires #[trigger] div_ensures::<f64>(x, y, o) ensures canon(o) == fdiv(x, y) { ax_div(x, y, o); lemma_fdiv(x, y, o); }
pub broadcast proof fn auto_sqrt(x: f64, o: f64) requires #[trigger] sqrt_ensures(x, o) ensures canon(o) == fsqrt(x) { ax_sqrt(x, o); lemma_fsqrt(x, o); }
pub broadcast proof fn auto_fma(a: f64, b: f64, c: f64, o: f64) requires #[trigger] fma_ensures(a, b, c, o) ensures canon(o) == ffma(a, b, c) { ax_fma(a, b, c, o); lemma_ffma(a, b, c, o); }
pub broadcast proof fn auto_neg(x: f64, o: f64) requires #[trigger] neg_ensures::<f64>(x, o) ensures canon(o) == fneg(x) { ax_neg(x, o); lemma_fneg(x, o); }

/// `n as f64` for an integer (|n| <= 2^64), as an exact spec function
pub open spec fn ffrom_int(n: int) -> f64 { choose|o: f64| res_from_int(n, o) }
pub proof fn lemma_ffrom_int(n: int, o: f64)
    requires res_from_int(n, o), -0x1_0000_0000_0000_0000 <= n <= 0x1_0000_0000_0000_0000,
    ensures o == ffrom_int(n),
{
    let g = ffrom_int(n);
    assert(res_from_int(n, g));
    lemma_consts();
    if n >= 1 { lemma_rnd_int(1); lemma_rnd_mono(1 as real, n as real); }
    if n <= -1 { lemma_rnd_int(-1); lemma_rnd_mono(n as real, -(1 as real)); }
    lemma_val_eq(o, g);
}
pub broadcast proof fn auto_from_i64(n: i64, o: f64) requires #[trigger] float_cast_spec::<i64, f64>(n, o) ensures o == ffrom_int(n as int) { ax_from_i64(n, o); lemma_ffrom_int(n as int, o); }
pub broadcast proof fn auto_from_i32(n: i32, o: f64) requires #[trigger] float_cast_spec::<i32, f64>(n, o) ensures o == ffrom_int(n as int) { ax_from_i32(n, o); lemma_ffrom_int(n as int, o); }
pub broadcast proof fn auto_from_u64(n: u64, o: f64) requires #[trigger] float_cast_spec::<u64, f64>(n, o) ensures o == ffrom_int(n as int) { ax_from_u64(n, o); lemma_ffrom_int(n as int, o); }
pub broadcast proof fn auto_from_u32(n: u32, o: f64) requires #[trigger] float_cast_spec::<u32, f64>(n, o) ensures o == ffrom_int(n as int) { ax_from_u32(n, o); lemma_ffrom_int(n as int, o); }
pub broadcast proof fn auto_from_usize(n: usize, o: f64) requires #[trigger] float_cast_spec::<usize, f64>(n, o) ensures o == ffrom_int(n as int) { ax_from_usize(n, o); lemma_ffrom_int(n as int, o); }

// ---------------------------------------------------------------- values of the exact functions (finite, no overflow)
// Use these to reason about intermediate results of nested expressions, e.g. `fadd(a, b)` in `(a + b) + c`.

pub proof fn lemma_fadd_val(x: f64, y: f64)
    requires fin(x), fin(y), rabs(fval(x) + fval(y)) <= MAXF(),
    ensures fin(fadd(x, y)), fval(fadd(x, y)) == rnd(fval(x) + fval(y)),
{ lemma_res_add_exists(x, y); lemma_consts(); }

pub proof fn lemma_fsub_val(x: f64, y: f64)
    requires fin(x), fin(y), rabs(fval(x) - fval(y)) <= MAXF(),
    ensures fin(fsub(x, y)), fval(fsub(x, y)) == rnd(fval(x) - fval(y)),
{ lemma_res_sub_exists(x, y); lemma_consts(); }

pub proof fn lemma_fmul_val(x: f64, y: f64)
    requires fin(x), fin(y), rabs(fval(x) * fval(y)) <= MAXF(),
    ensures fin(fmul(x, y)), fval(fmul(x, y)) == rnd(fval(x) * fval(y)),
{ lemma_res_mul_exists(x, y); lemma_consts(); }

pub proof fn lemma_fdiv_val(x: f64, y: f64)
    requires fin(x), fin(y), fval(y) != (0 as real), rabs(fval(x) / fval(y)) <= MAXF(),
    ensures fin(fdiv(x, y)), fval(fdiv(x, y)) == rnd(fval(x) / fval(y)),
{ lemma_res_div_exists(x, y); lemma_consts(); }

pub proof fn lemma_ffma_val(a: f64, b: f64, c: f64)
    requires fin(a), fin(b), fin(c), rabs(fval(a) * fval(b) + fval(c)) <= MAXF(),
    ensures fin(ffma(a, b, c)), fval(ffma(a, b, c)) == rnd(fval(a) * fval(b) + fval(c)),
{ lemma_res_fma_exists(a, b, c); lemma_consts(); }

/// a result equal (after canon) to a finite exact value is that value
pub proof fn lemma_canon_eq_fin(r: f64, v: f64) requires canon(r) == v, fin(v) ensures r == v { lemma_cnan(); }

// ---------------------------------------------------------------- rewrite rules (proved, for all inputs)

proof fn lemma_lits()
    ensures fin(2.0f64), fval(2.0f64) == (2 as real), !neg(2.0f64), fin(0.5f64), fval(0.5f64) == (1 as real) / (2 as real), !neg(0.5f64),
        fin(1.0f64), fval(1.0f64) == (1 as real), !neg(1.0f64), fin(0.0f64), fval(0.0f64) == (0 as real), !neg(0.0f64),
{
    lit_two(); lit_half(); lit_one(); lit_zero();
    lemma_fields(2.0f64, 0x4000_0000_0000_0000u64); lemma_fields(0.5f64, 0x3FE0_0000_0000_0000u64); lemma_fields(0.0f64, 0u64);
}

pub proof fn lemma_add_comm(x: f64, y: f64) ensures fadd(x, y) == fadd(y, x) {
    let (a, b) = (canon(x), canon(y));
    lemma_res_add_exists(a, b);
    assert(res_add(b, a, radd(a, b)));
    lemma_fadd(b, a, radd(a, b)); auto_canon(x); auto_canon(y);
}

pub proof fn lemma_mul_comm(x: f64, y: f64) ensures fmul(x, y) == fmul(y, x) {
    let (a, b) = (canon(x), canon(y));
    lemma_res_mul_exists(a, b);
    assert(res_mul(b, a, rmul(a, b)));
    lemma_fmul(b, a, rmul(a, b)); auto_canon(x); auto_canon(y);
}

/// x * 2.0 == x + x
pub proof fn lemma_mul_two(x: f64) ensures fmul(x, 2.0f64) == fadd(x, x) {
    lemma_lits(); lemma_cnan();
    let a = canon(x);
    lemma_res_add_exists(a, a);
    lemma_fval_sign(a);
    assert(fval(a) * fval(2.0f64) == fval(a) + fval(a));
    assert(res_mul(a, 2.0f64, radd(a, a)));
    lemma_fmul(a, 2.0f64, radd(a, a)); auto_canon(x);
}

/// x * 0.5 == x / 2.0
pub proof fn lemma_mul_half(x: f64) ensures fmul(x, 0.5f64) == fdiv(x, 2.0f64) {
    lemma_lits(); lemma_cnan();
    let a = canon(x);
    lemma_res_div_exists(a, 2.0f64);
    assert(fval(a) * fval(0.5f64) == fval(a) / fval(2.0f64)) by (nonlinear_arith)
        requires fval(0.5f64) == (1 as real) / (2 as real), fval(2.0f64) == (2 as real);
    assert(res_mul(a, 0.5f64, rdiv(a, 2.0f64)));
    lemma_fmul(a, 0.5f64, rdiv(a, 2.0f64)); auto_canon(x);
}

/// x * 1.0 == x (up to NaN payload)
pub proof fn lemma_mul_one(x: f64) ensures fmul(x, 1.0f64) == canon(x) {
    lemma_lits(); lemma_cnan();
    let a = canon(x);
    lemma_fval_sign(a);
    if fin(a) { lemma_rnd_repr(a); lemma_fin_bound(a); lemma_consts(); }
    assert(res_mul(a, 1.0f64, a));
    lemma_fmul(a, 1.0f64, a); auto_canon(x);
}

/// x - y == x + (-y)
pub proof fn lemma_sub_neg(x: f64, y: f64) ensures fsub(x, y) == fadd(x, fneg(y)) {
    lemma_cnan();
    let (a, b) = (canon(x), canon(y));
    lemma_flip(y); lemma_flip(b);
    lemma_res_sub_exists(a, b);
    assert(res_add(a, canon(flip(y)), rsub(a, b)));
    lemma_fadd(a, canon(flip(y)), rsub(a, b)); auto_canon(x); auto_canon(flip(y));
}

/// x + (-0.0) == x (up to NaN payload); NOTE x + 0.0 is not x when x is -0.0
pub proof fn lemma_add_neg_zero(x: f64) ensures fadd(x, fneg(0.0f64)) == canon(x) {
    lemma_lits(); lemma_cnan();
    lemma_flip(0.0f64);
    let mz = flip(0.0f64);
    let a = canon(x);
    lemma_fval_sign(a);
    if fin(a) { lemma_rnd_repr(a); lemma_fin_bound(a); lemma_consts(); }
    assert(res_add(a, mz, a));
    lemma_fadd(a, mz, a); auto_canon(x);
}

// ---------------------------------------------------------------- literals

/// Literal helper: from a float's known bit pattern to its fields (proved, not trusted).
pub proof fn lemma_fields(x: f64, b: u64)
    requires x.to_bits_spec() == b,
    ensures fbits_exp(x) == ((b >> 52u64) & 0x7ffu64) as int, fbits_man(x) == (b & 0xF_FFFF_FFFF_FFFFu64) as int,
        x.is_sign_negative_spec() == (b >= 0x8000_0000_0000_0000u64),
{}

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

pub proof fn lit_one() ensures fval(1.0f64) == (1 as real), fin(1.0f64), !neg(1.0f64) {
    reveal(fval);
    lemma_fields(1.0f64, 0x3FF0_0000_0000_0000u64);
    assert(((0x3FF0_0000_0000_0000u64 >> 52u64) & 0x7ffu64) == 1023u64) by (compute);
    assert((0x3FF0_0000_0000_0000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
    assert(p2(1023 - 1075) == (1 as real) / (pow2(52) as real));
    assert(pow2(52) == 0x10_0000_0000_0000nat) by (compute_only);
    assert((0x10_0000_0000_0000 as real) * ((1 as real) / (0x10_0000_0000_0000 as real)) == (1 as real)) by (nonlinear_arith);
}

pub proof fn lit_zero() ensures fval(0.0f64) == (0 as real), fin(0.0f64) {
    reveal(fval);
    lemma_fields(0.0f64, 0u64);
    assert(((0u64 >> 52u64) & 0x7ffu64) == 0u64) by (compute);
    assert((0u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
}


/// rounding error of a float sum/difference, no-overflow form
pub proof fn lemma_rnd_err_add(x: f64, y: f64)
    requires fin(x), fin(y), rabs(fval(x) + fval(y)) <= MAXF(),
    ensures
        rabs(rnd(fval(x) + fval(y)) - (fval(x) + fval(y))) <= U() * rabs(fval(x) + fval(y)),
        rabs(rnd(fval(x) + fval(y)) - (fval(x) + fval(y))) <= UT() * rabs(fval(x) + fval(y)),
{ lemma_consts(); lemma_rnd_err_sum(x, y, fval(x) + fval(y)); }


// ---------------------------------------------------------------- Iterator::sum

/// the empty sum is -0.0; each item is added on the right
pub proof fn lemma_fsum_empty() ensures fsum_seq(Seq::<f64>::empty()) == fneg(0.0f64) {}
pub proof fn lemma_fsum_push(s: Seq<f64>, x: f64) ensures fsum_seq(s.push(x)) == fadd(fsum_seq(s), x) {
    assert(s.push(x).drop_last() =~= s);
}
/// the sum of a nonempty sequence adds its last item to the sum of the rest
pub proof fn lemma_fsum_last(s: Seq<f64>) requires s.len() > 0
    ensures fsum_seq(s) == fadd(fsum_seq(s.subrange(0, s.len() - 1)), s[s.len() - 1]) {
    assert(s.drop_last() =~= s.subrange(0, s.len() - 1));
}
/// sums of item-wise equal sequences (up to NaN payload) are equal
pub proof fn lemma_fsum_same(a: Seq<f64>, b: Seq<f64>) requires same_seq(a, b) ensures fsum_seq(a) == fsum_seq(b)
    decreases a.len()
{
    if a.len() > 0 {
        let (a0, b0) = (a.drop_last(), b.drop_last());
        assert(same_seq(a0, b0)) by {
            assert forall|i: int| 0 <= i < a0.len() implies #[trigger] same(a0[i], b0[i]) by { assert(same(a[i], b[i])); }
        }
        lemma_fsum_same(a0, b0);
        assert(same(a.last(), b.last()));
    }
}

} // verus!
