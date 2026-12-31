//! Provides the [gamma](https://en.wikipedia.org/wiki/Gamma_function) and
//! related functions

use crate::consts;
use crate::prec;
use core::f64::consts as f64_consts;
use crate::vopt_ieee64::*;
use vstd::prelude::*;
#[cfg(not(feature = "std"))]
use num_traits::Float as _;

/// Represents the errors that can occur when computing any of the incomplete
/// gamma functions.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[non_exhaustive]
pub enum GammaFuncError {
    /// `a` is infinite, zero or less than zero.
    AInvalid,

    /// `x` is infinite, zero or less than zero.
    XInvalid,
}

impl core::fmt::Display for GammaFuncError {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        match self {
            GammaFuncError::AInvalid => write!(f, "a is infinite, zero or less than zero"),
            GammaFuncError::XInvalid => write!(f, "x is infinite, zero or less than zero"),
        }
    }
}

impl core::error::Error for GammaFuncError {}

/// Auxiliary variable when evaluating the `gamma_ln` function
const GAMMA_R: f64 = 10.900511;

/// Polynomial coefficients for approximating the `gamma_ln` function
const GAMMA_DK: &[f64] = &[
    2.48574089138753565546e-5,
    1.05142378581721974210,
    -3.45687097222016235469,
    4.51227709466894823700,
    -2.98285225323576655721,
    1.05639711577126713077,
    -1.95428773191645869583e-1,
    1.70970543404441224307e-2,
    -5.71926117404305781283e-4,
    4.63399473359905636708e-6,
    -2.71994908488607703910e-9,
];

/// Computes the logarithm of the gamma function
/// with an accuracy of 16 floating point digits.
/// The implementation is derived from
/// "An Analysis of the Lanczos Gamma Approximation",
/// Glendon Ralph Pugh, 2004 p. 116
pub fn ln_gamma(x: f64) -> f64 {
    if x < 0.5 {
        let s = GAMMA_DK
            .iter()
            .enumerate()
            .skip(1)
            .fold(GAMMA_DK[0], |s, t| s + t.1 / (t.0 as f64 - x));

        consts::LN_PI
            - (f64_consts::PI * x).sin().ln()
            - s.ln()
            - consts::LN_2_SQRT_E_OVER_PI
            - (0.5 - x) * ((0.5 - x + GAMMA_R) / f64_consts::E).ln()
    } else {
        let s = GAMMA_DK
            .iter()
            .enumerate()
            .skip(1)
            .fold(GAMMA_DK[0], |s, t| s + t.1 / (x + t.0 as f64 - 1.0));

        s.ln()
            + consts::LN_2_SQRT_E_OVER_PI
            + (x - 0.5) * ((x - 0.5 + GAMMA_R) / f64_consts::E).ln()
    }
}

/// Computes the gamma function with an accuracy
/// of 16 floating point digits. The implementation
/// is derived from "An Analysis of the Lanczos Gamma Approximation",
/// Glendon Ralph Pugh, 2004 p. 116
pub fn gamma(x: f64) -> f64 {
    if x < 0.5 {
        let s = GAMMA_DK
            .iter()
            .enumerate()
            .skip(1)
            .fold(GAMMA_DK[0], |s, t| s + t.1 / (t.0 as f64 - x));

        f64_consts::PI
            / ((f64_consts::PI * x).sin()
                * s
                * consts::TWO_SQRT_E_OVER_PI
                * ((0.5 - x + GAMMA_R) / f64_consts::E).powf(0.5 - x))
    } else {
        let s = GAMMA_DK
            .iter()
            .enumerate()
            .skip(1)
            .fold(GAMMA_DK[0], |s, t| s + t.1 / (x + t.0 as f64 - 1.0));

        s * consts::TWO_SQRT_E_OVER_PI * ((x - 0.5 + GAMMA_R) / f64_consts::E).powf(x - 0.5)
    }
}

/// Computes the upper incomplete gamma function
/// `Gamma(a,x) = int(exp(-t)t^(a-1), t=0..x) for a > 0, x > 0`
/// where `a` is the argument for the gamma function and
/// `x` is the lower intergral limit.
///
/// # Panics
///
/// if `a` or `x` are not in `(0, +inf)`
pub fn gamma_ui(a: f64, x: f64) -> f64 {
    checked_gamma_ui(a, x).unwrap()
}

/// Computes the upper incomplete gamma function
/// `Gamma(a,x) = int(exp(-t)t^(a-1), t=0..x) for a > 0, x > 0`
/// where `a` is the argument for the gamma function and
/// `x` is the lower intergral limit.
///
/// # Errors
///
/// if `a` or `x` are not in `(0, +inf)`
pub fn checked_gamma_ui(a: f64, x: f64) -> Result<f64, GammaFuncError> {
    checked_gamma_ur(a, x).map(|x| x * gamma(a))
}

/// Computes the lower incomplete gamma function
/// `gamma(a,x) = int(exp(-t)t^(a-1), t=0..x) for a > 0, x > 0`
/// where `a` is the argument for the gamma function and `x`
/// is the upper integral limit.
///
///
/// # Panics
///
/// if `a` or `x` are not in `(0, +inf)`
pub fn gamma_li(a: f64, x: f64) -> f64 {
    checked_gamma_li(a, x).unwrap()
}

/// Computes the lower incomplete gamma function
/// `gamma(a,x) = int(exp(-t)t^(a-1), t=0..x) for a > 0, x > 0`
/// where `a` is the argument for the gamma function and `x`
/// is the upper integral limit.
///
///
/// # Errors
///
/// if `a` or `x` are not in `(0, +inf)`
pub fn checked_gamma_li(a: f64, x: f64) -> Result<f64, GammaFuncError> {
    checked_gamma_lr(a, x).map(|x| x * gamma(a))
}

/// Computes the upper incomplete regularized gamma function
/// `Q(a,x) = 1 / Gamma(a) * int(exp(-t)t^(a-1), t=0..x) for a > 0, x > 0`
/// where `a` is the argument for the gamma function and
/// `x` is the lower integral limit.
///
/// # Remarks
///
/// Returns `f64::NAN` if either argument is `f64::NAN`
///
/// # Panics
///
/// if `a` or `x` are not in `(0, +inf)`
pub fn gamma_ur(a: f64, x: f64) -> f64 {
    checked_gamma_ur(a, x).unwrap()
}

/// Computes the upper incomplete regularized gamma function
/// `Q(a,x) = 1 / Gamma(a) * int(exp(-t)t^(a-1), t=0..x) for a > 0, x > 0`
/// where `a` is the argument for the gamma function and
/// `x` is the lower integral limit.
///
/// # Remarks
///
/// Returns `f64::NAN` if either argument is `f64::NAN`
///
/// # Errors
///
/// if `a` or `x` are not in `(0, +inf)`
pub fn checked_gamma_ur(a: f64, x: f64) -> Result<f64, GammaFuncError> {
    if a.is_nan() || x.is_nan() {
        return Ok(f64::NAN);
    }
    if a <= 0.0 || a == f64::INFINITY {
        return Err(GammaFuncError::AInvalid);
    }
    if x <= 0.0 || x == f64::INFINITY {
        return Err(GammaFuncError::XInvalid);
    }

    let eps = 0.000000000000001;
    let big = 4503599627370496.0;
    let big_inv = 2.22044604925031308085e-16;

    if x < 1.0 || x <= a {
        return Ok(1.0 - gamma_lr(a, x));
    }

    let mut ax = a * x.ln() - x - ln_gamma(a);
    if ax < -709.78271289338399 {
        return if a < x { Ok(0.0) } else { Ok(1.0) };
    }

    ax = ax.exp();
    let mut y = 1.0 - a;
    let mut z = x + y + 1.0;
    let mut c = 0.0;
    let mut pkm2 = 1.0;
    let mut qkm2 = x;
    let mut pkm1 = x + 1.0;
    let mut qkm1 = z * x;
    let mut ans = pkm1 / qkm1;
    loop {
        y += 1.0;
        z += 2.0;
        c += 1.0;
        let yc = y * c;
        let pk = pkm1 * z - pkm2 * yc;
        let qk = qkm1 * z - qkm2 * yc;

        pkm2 = pkm1;
        pkm1 = pk;
        qkm2 = qkm1;
        qkm1 = qk;

        if pk.abs() > big {
            pkm2 *= big_inv;
            pkm1 *= big_inv;
            qkm2 *= big_inv;
            qkm1 *= big_inv;
        }

        if qk != 0.0 {
            let r = pk / qk;
            let t = ((ans - r) / r).abs();
            ans = r;

            if t <= eps {
                break;
            }
        }
    }
    Ok(ans * ax)
}

/// Computes the lower incomplete regularized gamma function
/// `P(a,x) = 1 / Gamma(a) * int(exp(-t)t^(a-1), t=0..x) for real a > 0, x > 0`
/// where `a` is the argument for the gamma function and `x` is the upper
/// integral limit.
///
/// # Remarks
///
/// Returns `f64::NAN` if either argument is `f64::NAN`
///
/// # Panics
///
/// if `a` or `x` are not in `(0, +inf)`
pub fn gamma_lr(a: f64, x: f64) -> f64 {
    checked_gamma_lr(a, x).unwrap()
}

/// Computes the lower incomplete regularized gamma function
/// `P(a,x) = 1 / Gamma(a) * int(exp(-t)t^(a-1), t=0..x) for real a > 0, x > 0`
/// where `a` is the argument for the gamma function and `x` is the upper
/// integral limit.
///
/// # Remarks
///
/// Returns `f64::NAN` if either argument is `f64::NAN`
///
/// # Errors
///
/// if `a` or `x` are not in `(0, +inf)`
pub fn checked_gamma_lr(a: f64, x: f64) -> Result<f64, GammaFuncError> {
    if a.is_nan() || x.is_nan() {
        return Ok(f64::NAN);
    }
    if a <= 0.0 || a == f64::INFINITY {
        return Err(GammaFuncError::AInvalid);
    }
    if x <= 0.0 || x == f64::INFINITY {
        return Err(GammaFuncError::XInvalid);
    }

    let eps = 0.000000000000001;
    let big = 4503599627370496.0;
    let big_inv = 2.22044604925031308085e-16;

    if prec::ulps_eq!(a, 0.0, epsilon = 0.0) {
        return Ok(1.0);
    }
    if prec::ulps_eq!(x, 0.0, epsilon = 0.0) {
        return Ok(0.0);
    }

    let ax = a * x.ln() - x - ln_gamma(a);
    if ax < -709.78271289338399 {
        if a < x {
            return Ok(1.0);
        }
        return Ok(0.0);
    }
    if x <= 1.0 || x <= a {
        let mut r2 = a;
        let mut c2 = 1.0;
        let mut ans2 = 1.0;
        loop {
            r2 += 1.0;
            c2 *= x / r2;
            ans2 += c2;

            if c2 / ans2 <= eps {
                break;
            }
        }
        return Ok(ax.exp() * ans2 / a);
    }

    let mut y = 1.0 - a;
    let mut z = x + y + 1.0;
    let mut c = 0;

    let mut p3 = 1.0;
    let mut q3 = x;
    let mut p2 = x + 1.0;
    let mut q2 = z * x;
    let mut ans = p2 / q2;

    loop {
        y += 1.0;
        z += 2.0;
        c += 1;
        let yc = y * f64::from(c);

        let p = p2 * z - p3 * yc;
        let q = q2 * z - q3 * yc;

        p3 = p2;
        p2 = p;
        q3 = q2;
        q2 = q;

        if p.abs() > big {
            p3 *= big_inv;
            p2 *= big_inv;
            q3 *= big_inv;
            q2 *= big_inv;
        }

        if q != 0.0 {
            let nextans = p / q;
            let error = ((ans - nextans) / nextans).abs();
            ans = nextans;

            if error <= eps {
                break;
            }
        }
    }
    Ok(1.0 - ax.exp() * ans)
}

verus! {

/// Computes the Digamma function which is defined as the derivative of
/// the log of the gamma function. The implementation is based on
/// "Algorithm AS 103", Jose Bernardo, Applied Statistics, Volume 25, Number 3
/// 1976, pages 315 - 317
pub fn digamma(x: f64) -> (r: f64)
    ensures
        exists|z: f64| (if vdg_special(x) || cmp_le(12.0f64, vdg_arg(x)) { same(z, vdg_arg(x)) } else { rabs(fval(z) - (25 as real) / (2 as real)) <= (1 as real) / (2 as real) && fin(z) }) && #[trigger] vdg_shifted(vdg_arg(x), z) && exists|s: f64| (if vdg_special(x) { same(s, vdg(x)) } else if fin(fln(z)) { rabs(fval(s) - vdg_real(vdg_arg(x), z)) <= vdg_err(vdg_arg(x), z) && fin(s) } else { same(s, fln(z)) }) && same(r, #[trigger] vdg_result(x, s)),
{
    broadcast use {auto_add, auto_sub, auto_mul, auto_div, auto_neg, auto_cnan, auto_canon, ax_eq, ax_lt, ax_le, ax_ge, ax_gt};
    let d1 = vopt_fneg(0.57721566490153286);
    let d2 = 1.6449340668482264365;
    let s = 1e-6;

    proof { dg_lits(); dg_pi(); }
    if x > s {
        proof { cd_direct(x); }
        return digamma_pos(x);
    }
    if x == f64::NEG_INFINITY || x.is_nan() {
        proof { dg_special(x); }
        return f64::NAN;
    }
    if x <= 0.0 && x.floor() == x {
        proof { dg_special(x); }
        return f64::NEG_INFINITY;
    }
    if x < 0.0 {
        proof {
            cd_reflected(x);
            dg_reflect_eq(x);
        }
        return digamma_pos(1.0 - x) + f64_consts::PI / (vopt_fneg(f64_consts::PI) * x).tan();
    }
    proof { dg_special(x); }
    d1 - 1.0 / x + d2 * x
}

/// `digamma` for `x > 1e-6`: shifts `x` up to `z >= 12`, then uses the asymptotic series.
///
/// The shift adds `1.0` until `z >= 12`, but in strides of 4, 4, 2 or 0, and 2 or 1, summing the
/// reciprocals of each stride together. `z` ends in 12..=13, at `x` plus a whole number of steps up
/// to rounding.
#[verifier::rlimit(40)]
fn digamma_pos(x: f64) -> (r: f64)
    requires cmp_lt(0.000001f64, x),
    ensures exists|z: f64| #[trigger] dg_main(x, z, canon(r)),
{
    broadcast use {auto_add, auto_mul, auto_div, auto_cnan, auto_canon, ax_lt, ax_ge};
    if x >= 12.0 {
        proof { cd_high(x); lemma_cnan(); }
        return digamma_tail(x, 0.0);
    }

    let mut sum = 0.0;
    let mut z = x;
    let ghost mut n: nat = 0;
    let ghost y = fval(x);
    proof { dg_lits(); cd_lits(); cd_start(x); }
    if z < 4.0 {
        proof { cd_block_a(x); n = 4; }
        sum = recip_sum4(z);
        z = z + 1.0 + 1.0 + 2.0;
    } else {
        proof { cd_weaken(y, 0, z, sum, 0.0real, 0.0real, 0.0real, 20.0real, 9.2real, 16.9real); }
    }
    // 4 <= z < 12
    assert(cd_st(y, n, z, sum, 20.0real, 9.2real, 16.9real) && n <= 4 && 4.0real <= fval(z) <= 12.0real);
    if z < 8.0 {
        proof { cd_block_b(y, n, z, sum); n = n + 4; }
        sum += recip_sum4(z);
        z += 4.0;
    } else {
        proof { cd_weaken(y, n, z, sum, 20.0real, 9.2real, 16.9real, 32.1real, 10.2real, 30.0real); }
    }
    assert(cd_st(y, n, z, sum, 32.1real, 10.2real, 30.0real) && n <= 8 && 8.0real <= fval(z) <= 12.0real);
    // 8 <= z <= 12: the number of remaining steps
    // (1 to 4) is hard to predict, so select constants instead of branching.
    if z < 12.0 {
        // k == 2: 1/z + 1/(z+1) == 2 (z + 1/2) / (z (z+1)); k == 0: nothing
        let k = if z < 10.0 { 2.0 } else { 0.0 };
        let ghost j: nat = if fval(z) < 10.0real { 2 } else { 0 };
        proof { cd_block_c(y, n, z, sum, k, j); n = n + j; }
        sum += k * (z + 0.5) / (z * (z + 1.0));
        z += k;
        assert(cd_st(y, n, z, sum, 44.2real, 11.2real, 35.3real) && n <= 10 && 10.0real <= fval(z) <= 12.0real && fin(z));
        // 10 <= z < 12: one or two steps left
        let k = if z < 11.0 { 1.0 } else { 0.0 };
        let ghost j: nat = if fval(z) < 11.0real { 2 } else { 1 };
        assert(if fval(z) < 11.0real { k == 1.0f64 && j == 2 } else { k == 0.0f64 && j == 1 });
        let ghost (z1, s1) = (z, sum);
        proof { cd_block_d(y, n, z, sum, k, j); n = n + j; }
        sum += 1.0 / z + k / (z + 1.0);
        assert(sum == fadd(s1, cd_g1(z1, k)));
        z += 1.0 + k;
        assert(z == fadd(z1, fadd(1.0f64, k)));
    } else {
        proof { cd_weaken(y, n, z, sum, 32.1real, 10.2real, 30.0real, 57.3real, 12.2real, 40.1real); }
    }
    assert(cd_st(y, n, z, sum, 57.3real, 12.2real, 40.1real));
    proof { cd_low(x, n, z, sum); lemma_cnan(); }
    digamma_tail(z, sum)
}

/// `1/z + 1/(z+1) + 1/(z+2) + 1/(z+3)`
#[inline(always)]
fn recip_sum4(z: f64) -> (r: f64)
    ensures canon(r) == cd_rs4(z),
{
    broadcast use {auto_add, auto_mul, auto_div, auto_cnan, auto_canon};
    let a = z * (z + 3.0);
    let b = a + 2.0; // (z+1)(z+2)
    (2.0 * z + 3.0) * (a + b) / (a * b)
}

/// The asymptotic series of `digamma(z)` for `z >= 12`, minus `sum`.
#[inline(always)]
fn digamma_tail(z: f64, sum: f64) -> (r: f64)
    ensures canon(r) == cd_tail(z, sum),
{
    broadcast use {auto_add, auto_sub, auto_mul, auto_div, auto_cnan, auto_canon};
    let s3 = 1.0 / 12.0;
    let s4 = 1.0 / 120.0;
    let s5 = 1.0 / 252.0;
    let s6 = 1.0 / 240.0;
    let s7 = 1.0 / 132.0;

    let i = 1.0 / z;
    let r = i * i;
    let p = (s3 - r * s4) + (r * r) * ((s5 - r * s6) + (r * r) * s7);
    // same order as the plain algorithm, so the rounding error stays the same
    ((z.ln() - 0.5 * i) - sum) - r * p
}

// ---- vopt: contract of digamma
/// -infinity, as the function returns it at the poles 0, -1, -2, ...
pub open spec fn vdg_neg_inf() -> f64 { choose|f: f64| vstd::float::FloatBitsProperties::to_bits_spec(&f) == 0xfff0_0000_0000_0000u64 }
/// PI as in core::f64::consts
pub open spec fn vdg_pi() -> f64 { choose|f: f64| vstd::float::FloatBitsProperties::to_bits_spec(&f) == 0x4009_21fb_5444_2d18u64 }

// ---- bit-exact description of the original
/// the asymptotic series at z >= 12, added to the accumulated `res`
pub open spec fn vdg_finish(res: f64, z: f64) -> f64 {
    let r = fdiv(1.0f64, z);
    let r2 = fmul(r, r);
    let s3 = fdiv(1.0f64, 12.0f64);
    let s4 = fdiv(1.0f64, 120.0f64);
    let s5 = fdiv(1.0f64, 252.0f64);
    let s6 = fdiv(1.0f64, 240.0f64);
    let s7 = fdiv(1.0f64, 132.0f64);
    fsub(
        fadd(res, fsub(fln(z), fmul(0.5f64, r))),
        fmul(r2, fsub(s3, fmul(r2, fsub(s4, fmul(r2, fsub(s5, fmul(r2, fsub(s6, fmul(r2, s7))))))))),
    )
}
/// the upward recurrence `while z < 12 { res -= 1/z; z += 1 }` (at most `fuel` steps), then the series
pub open spec fn vdg_loop(res: f64, z: f64, fuel: nat) -> f64
    decreases fuel
{
    if fuel > 0 && cmp_lt(z, 12.0f64) {
        vdg_loop(fsub(res, fdiv(1.0f64, z)), fadd(z, 1.0f64), (fuel - 1) as nat)
    } else {
        vdg_finish(res, z)
    }
}
/// digamma for x > 0 (12 steps always reach z >= 12)
pub open spec fn vdg_pos(x: f64) -> f64 {
    if cmp_le(x, 0.000001f64) {
        fadd(fsub(fneg(0.57721566490153286f64), fdiv(1.0f64, x)), fmul(1.6449340668482264365f64, x))
    } else {
        vdg_loop(0.0f64, x, 12)
    }
}
/// the reflection term added to digamma(1 - x) for x < 0
pub open spec fn vdg_reflect(x: f64) -> f64 { fdiv(vdg_pi(), ftan(fmul(fneg(vdg_pi()), x))) }
/// a pole: x is 0 or a negative integer
pub open spec fn vdg_pole(x: f64) -> bool { cmp_le(x, 0.0f64) && cmp_eq(ffloor(x), x) }
pub open spec fn vdg(x: f64) -> f64 {
    if isnan(x) || (isinf(x) && neg(x)) { cnan() }
    else if vdg_pole(x) { vdg_neg_inf() }
    else if cmp_lt(x, 0.0f64) { fadd(vdg_pos(fsub(1.0f64, x)), vdg_reflect(x)) }
    else { vdg_pos(x) }
}

// ---- pieces of the bound contract
/// inputs whose result stays bit-exact: NaN, -inf, the poles, and 0 < x <= 1e-6
pub open spec fn vdg_special(x: f64) -> bool {
    isnan(x) || (isinf(x) && neg(x)) || vdg_pole(x) || (!cmp_lt(x, 0.0f64) && cmp_le(x, 0.000001f64))
}
/// the positive argument the recurrence and series run on: 1 - x (rounded) for x < 0, else x
pub open spec fn vdg_arg(x: f64) -> f64 { if cmp_lt(x, 0.0f64) { fsub(1.0f64, x) } else { x } }
/// the result, given s = digamma(vdg_arg(x)): the reflection for x < 0 is computed exactly as before
pub open spec fn vdg_result(x: f64, s: f64) -> f64 {
    if !vdg_special(x) && cmp_lt(x, 0.0f64) { fadd(s, vdg_reflect(x)) } else { s }
}

// ---- exact real quantities for the error bound
/// 1/y + 1/(y+1) + ... + 1/(y+n-1)
pub open spec fn vdg_recips(y: real, n: nat) -> real
    decreases n
{
    if n == 0 { 0 as real } else { vdg_recips(y, (n - 1) as nat) + (1 as real) / (y + ((n - 1) as real)) }
}
/// ln(w) - vdg_asym(w) is the series: 1/(2w) + 1/(12w^2) - 1/(120w^4) + 1/(252w^6) - 1/(240w^8) + 1/(132w^10)
pub open spec fn vdg_asym(w: real) -> real {
    let t = (1 as real) / (w * w);
    (1 as real) / ((2 as real) * w)
        + t * ((1 as real) / (12 as real) - t * ((1 as real) / (120 as real) - t * ((1 as real) / (252 as real)
        - t * ((1 as real) / (240 as real) - t * ((1 as real) / (132 as real))))))
}
/// d rounded to the nearest integer in 0..=k
pub open spec fn vdg_near(d: real, k: nat) -> nat
    decreases k
{
    if k == 0 { 0 } else if d >= (k as real) - (1 as real) / (2 as real) { k } else { vdg_near(d, (k - 1) as nat) }
}
/// number of recurrence steps that lead from y to z (0..=12)
pub open spec fn vdg_steps(y: f64, z: f64) -> nat { vdg_near(fval(z) - fval(y), 12) }
/// z is y plus a whole number of steps, up to the rounding of at most 12 additions
pub open spec fn vdg_shifted(y: f64, z: f64) -> bool {
    rabs(fval(z) - (fval(y) + (vdg_steps(y, z) as real))) <= (96 as real) * U()
}
/// the exact value of ln(z) - 1/y - ... - 1/(y+n-1) - asym(y+n), given the library's ln(z)
pub open spec fn vdg_real(y: f64, z: f64) -> real {
    if isinf(y) { fval(fln(z)) } else {
        fval(fln(z)) - vdg_recips(fval(y), vdg_steps(y, z)) - vdg_asym(fval(y) + (vdg_steps(y, z) as real))
    }
}
/// absolute error allowed
pub open spec fn vdg_err(y: f64, z: f64) -> real {
    if cmp_le(12.0f64, y) {
        (4 as real) * U() * (rabs(fval(fln(z))) + (1 as real))
    } else {
        (4 as real) * U() * (rabs(fval(fln(z))) + (4 as real) / fval(y) + (15 as real))
    }
}

// ---- error analysis of digamma: constants and single operations

proof fn dg_consts()
    ensures
        0.0real < U(), U() <= 0.000000000000001real, 0.0real < ETA(), ETA() <= U() * U(), 0.0real < TINY(), TINY() <= U() * U(),
        MAXF() + 1000000000000.0real <= OVF(), MAXF() >= 1000000000000.0real,
{
    lemma_consts();
    lemma_pow2_add(106, 969); lemma_pow2_add(106, 916); lemma_pow2_add(53, 53);
    lemma_pow2_pos(969); lemma_pow2_pos(916);
    assert(pow2(53) == 9007199254740992nat) by (compute_only);
    let u = U();
    let (a, b) = (pow2(969), pow2(916));
    assert(pow2(106) == 9007199254740992nat * 9007199254740992nat);
    let t = pow2(106);
    assert(u * u * (t as real) == 1.0real) by (nonlinear_arith)
        requires (9007199254740992 as real) * u == 1.0real, t == 9007199254740992nat * 9007199254740992nat;
    assert((1 as real) / ((t * a) as real) <= u * u) by (nonlinear_arith) requires u * u * (t as real) == 1.0real, a >= 1, t >= 1;
    assert((1 as real) / ((t * b) as real) <= u * u) by (nonlinear_arith) requires u * u * (t as real) == 1.0real, b >= 1, t >= 1;
    lemma_pow2_add(53, 971); lemma_pow2_add(64, 906); lemma_pow2_pos(906);
    assert(pow2(64) == 0x1_0000_0000_0000_0000nat) by (compute_only);
    assert(pow2(971) == 2 * pow2(970));
    assert(pow2(970) >= 0x1_0000_0000_0000_0000) by (nonlinear_arith) requires pow2(970) == 0x1_0000_0000_0000_0000 * pow2(906), pow2(906) >= 1;
}

proof fn dg_abs_mul(a: real, b: real, ma: real, mb: real)
    requires rabs(a) <= ma, rabs(b) <= mb,
    ensures rabs(a * b) <= ma * mb,
{
    assert(rabs(a * b) == rabs(a) * rabs(b)) by (nonlinear_arith);
    assert(rabs(a) * rabs(b) <= ma * mb) by (nonlinear_arith) requires 0.0real <= rabs(a) <= ma, 0.0real <= rabs(b) <= mb;
}

proof fn dg_add(x: f64, y: f64)
    requires fin(x), fin(y), rabs(fval(x) + fval(y)) < OVF(),
    ensures fin(fadd(x, y)), fval(fadd(x, y)) == rnd(fval(x) + fval(y)),
        rabs(fval(fadd(x, y)) - (fval(x) + fval(y))) <= U() * rabs(fval(x) + fval(y)),
{ lemma_res_add_exists(x, y); lemma_rnd_err_sum(x, y, fval(x) + fval(y)); }

proof fn dg_sub(x: f64, y: f64)
    requires fin(x), fin(y), rabs(fval(x) - fval(y)) < OVF(),
    ensures fin(fsub(x, y)), fval(fsub(x, y)) == rnd(fval(x) - fval(y)),
        rabs(fval(fsub(x, y)) - (fval(x) - fval(y))) <= U() * rabs(fval(x) - fval(y)),
{ lemma_res_sub_exists(x, y); lemma_rnd_err_sum(x, y, fval(x) - fval(y)); }

proof fn dg_mul(x: f64, y: f64)
    requires fin(x), fin(y), rabs(fval(x) * fval(y)) < OVF(),
    ensures fin(fmul(x, y)), fval(fmul(x, y)) == rnd(fval(x) * fval(y)),
        rabs(fval(fmul(x, y)) - fval(x) * fval(y)) <= U() * rabs(fval(x) * fval(y)) + U() * U(),
        rabs(fval(x) * fval(y)) >= U() * U() ==> rabs(fval(fmul(x, y)) - fval(x) * fval(y)) <= U() * rabs(fval(x) * fval(y)),
{ lemma_res_mul_exists(x, y); lemma_rnd_err(fval(x) * fval(y)); dg_consts(); }

proof fn dg_div(x: f64, y: f64)
    requires fin(x), fin(y), fval(y) != 0.0real, rabs(fval(x) / fval(y)) < OVF(),
    ensures fin(fdiv(x, y)), fval(fdiv(x, y)) == rnd(fval(x) / fval(y)),
        rabs(fval(fdiv(x, y)) - fval(x) / fval(y)) <= U() * rabs(fval(x) / fval(y)) + U() * U(),
        rabs(fval(x) / fval(y)) >= U() * U() ==> rabs(fval(fdiv(x, y)) - fval(x) / fval(y)) <= U() * rabs(fval(x) / fval(y)),
{ lemma_res_div_exists(x, y); lemma_rnd_err(fval(x) / fval(y)); dg_consts(); }

/// a float literal with exponent field e and mantissa field m
proof fn dg_lit(x: f64, b: u64, e: u64, m: u64, k: nat, q: nat)
    requires vstd::float::FloatBitsProperties::to_bits_spec(&x) == b, (b >> 52u64) & 0x7ffu64 == e,
        b & 0xF_FFFF_FFFF_FFFFu64 == m, b < 0x8000_0000_0000_0000u64, 0 < e < 1075, k == 1075 - e, pow2(k) == q,
    ensures fval(x) * (q as real) == ((m + 0x10_0000_0000_0000) as real),
{
    reveal(fval);
    lemma_fields(x, b);
    lemma_pow2_pos(k);
    let a = (m + 0x10_0000_0000_0000) as real;
    let r = q as real;
    assert(a * (1.0real / r) * r == a) by (nonlinear_arith) requires r >= 1.0real;
}

proof fn dg_lits()
    ensures
        fin(0.0f64), fval(0.0f64) == 0.0real, fin(0.5f64), fval(0.5f64) == 0.5real, fin(1.0f64), fval(1.0f64) == 1.0real,
        fin(12.0f64), fval(12.0f64) == 12.0real, fin(120.0f64), fval(120.0f64) == 120.0real,
        fin(252.0f64), fval(252.0f64) == 252.0real, fin(240.0f64), fval(240.0f64) == 240.0real,
        fin(132.0f64), fval(132.0f64) == 132.0real, fin(0.000001f64), 0.0000001real <= fval(0.000001f64) <= 0.00001real,
{
    lit_zero(); lit_half(); lit_one();
    assert(pow2(49) == 0x2_0000_0000_0000nat) by (compute_only);
    assert(pow2(46) == 0x4000_0000_0000nat) by (compute_only);
    assert(pow2(45) == 0x2000_0000_0000nat) by (compute_only);
    assert(pow2(72) == 0x100_0000_0000_0000_0000nat) by (compute_only);
    assert(((0x4028000000000000u64 >> 52u64) & 0x7ffu64) == 1026u64 && (0x4028000000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0x8000000000000u64) by (compute);
    dg_lit(12.0f64, 0x4028000000000000u64, 1026, 0x8000000000000, 49, 0x2_0000_0000_0000);
    assert(((0x405e000000000000u64 >> 52u64) & 0x7ffu64) == 1029u64 && (0x405e000000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0xe000000000000u64) by (compute);
    dg_lit(120.0f64, 0x405e000000000000u64, 1029, 0xe000000000000, 46, 0x4000_0000_0000);
    assert(((0x406f800000000000u64 >> 52u64) & 0x7ffu64) == 1030u64 && (0x406f800000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0xf800000000000u64) by (compute);
    dg_lit(252.0f64, 0x406f800000000000u64, 1030, 0xf800000000000, 45, 0x2000_0000_0000);
    assert(((0x406e000000000000u64 >> 52u64) & 0x7ffu64) == 1030u64 && (0x406e000000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0xe000000000000u64) by (compute);
    dg_lit(240.0f64, 0x406e000000000000u64, 1030, 0xe000000000000, 45, 0x2000_0000_0000);
    assert(((0x4060800000000000u64 >> 52u64) & 0x7ffu64) == 1030u64 && (0x4060800000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0x0800000000000u64) by (compute);
    dg_lit(132.0f64, 0x4060800000000000u64, 1030, 0x0800000000000, 45, 0x2000_0000_0000);
    assert(((0x3eb0c6f7a0b5ed8du64 >> 52u64) & 0x7ffu64) == 1003u64 && (0x3eb0c6f7a0b5ed8du64 & 0xF_FFFF_FFFF_FFFFu64) == 0x0c6f7a0b5ed8du64) by (compute);
    dg_lit(0.000001f64, 0x3eb0c6f7a0b5ed8du64, 1003, 0x0c6f7a0b5ed8d, 72, 0x100_0000_0000_0000_0000);
}

// ---- absolute errors in units of U()

/// x is finite and approximates the real e (|e| <= m) with error at most k U
spec fn ap(x: f64, e: real, m: real, k: real) -> bool {
    fin(x) && rabs(fval(x) - e) <= k * U() && rabs(e) <= m && 0.0real <= m <= 1.0real && 0.0real <= k <= 10.0real
}

proof fn ap_size(x: f64, e: real, m: real, k: real)
    requires ap(x, e, m, k),
    ensures rabs(fval(x)) <= m + 0.00001real, k * U() <= 0.00001real,
{
    dg_consts();
    assert(k * U() <= 0.00001real) by (nonlinear_arith) requires 0.0real <= k <= 10.0real, 0.0real < U() <= 0.000000000000001real;
}

proof fn ap_round(o: f64, v: real, e: real, m: real, k0: real, k: real)
    requires fin(o), rabs(fval(o) - v) <= U() * rabs(v) + U() * U(), rabs(v - e) <= k0 * U(), rabs(e) <= m,
        0.0real <= m <= 1.0real, 0.0real <= k0, k0 + m + 0.001real <= k <= 10.0real,
    ensures ap(o, e, m, k),
{
    dg_consts();
    let u = U();
    assert(k0 * u <= 0.0001real) by (nonlinear_arith) requires 0.0real <= k0 <= 10.0real, 0.0real < u <= 0.000000000000001real;
    assert(u * rabs(v) <= u * (m + 0.0001real)) by (nonlinear_arith) requires rabs(v) <= m + 0.0001real, 0.0real < u;
    assert(u * u <= 0.0001real * u) by (nonlinear_arith) requires 0.0real < u <= 0.000000000000001real;
    assert(k0 * u + u * (m + 0.0001real) + 0.0001real * u <= k * u) by (nonlinear_arith) requires k0 + m + 0.001real <= k, 0.0real < u;
}

proof fn ap_add(x: f64, y: f64, ex: real, ey: real, mx: real, my: real, kx: real, ky: real, m: real, k: real)
    requires ap(x, ex, mx, kx), ap(y, ey, my, ky), mx + my <= m <= 1.0real, kx + ky + m + 0.001real <= k <= 10.0real,
    ensures ap(fadd(x, y), ex + ey, m, k),
{
    ap_size(x, ex, mx, kx); ap_size(y, ey, my, ky); dg_consts();
    dg_add(x, y);
    assert((kx + ky) * U() == kx * U() + ky * U()) by (nonlinear_arith);
    assert(U() * U() >= 0.0real) by (nonlinear_arith);
    ap_round(fadd(x, y), fval(x) + fval(y), ex + ey, m, kx + ky, k);
}

proof fn ap_sub(x: f64, y: f64, ex: real, ey: real, mx: real, my: real, kx: real, ky: real, m: real, k: real)
    requires ap(x, ex, mx, kx), ap(y, ey, my, ky), mx + my <= m <= 1.0real || (0.0real <= ex <= m && 0.0real <= ey <= m <= 1.0real), kx + ky + m + 0.001real <= k <= 10.0real,
    ensures ap(fsub(x, y), ex - ey, m, k),
{
    ap_size(x, ex, mx, kx); ap_size(y, ey, my, ky); dg_consts();
    dg_sub(x, y);
    assert((kx + ky) * U() == kx * U() + ky * U()) by (nonlinear_arith);
    assert(U() * U() >= 0.0real) by (nonlinear_arith);
    ap_round(fsub(x, y), fval(x) - fval(y), ex - ey, m, kx + ky, k);
}

proof fn dg_dist(a: real, b: real, u: real)
    ensures a * (b * u) == (a * b) * u,
{ assert(a * (b * u) == (a * b) * u) by (nonlinear_arith); }

proof fn dg_expand(x: real, y: real, ex: real, ey: real, dx: real, dy: real)
    requires dx == x - ex, dy == y - ey,
    ensures x * y - ex * ey == ex * dy + dx * ey + dx * dy,
{
    assert((ex + dx) * (ey + dy) == ex * ey + ex * dy + dx * ey + dx * dy) by (nonlinear_arith);
}

proof fn ap_ku(k: real)
    requires 0.0real <= k <= 10.0real,
    ensures 0.0real <= k * U() <= 0.00001real, k * U() <= 10.0real * U(),
{
    dg_consts();
    assert(0.0real <= k * U() <= 10.0real * U()) by (nonlinear_arith) requires 0.0real <= k <= 10.0real, 0.0real < U();
}

proof fn ap_mul(x: f64, y: f64, ex: real, ey: real, mx: real, my: real, kx: real, ky: real, m: real, k: real)
    requires ap(x, ex, mx, kx), ap(y, ey, my, ky), mx * my <= m <= 1.0real, mx * ky + my * kx + m + 0.002real <= k <= 10.0real,
    ensures ap(fmul(x, y), ex * ey, m, k),
{
    ap_size(x, ex, mx, kx); ap_size(y, ey, my, ky); dg_consts();
    let u = U();
    let (dx, dy) = (fval(x) - ex, fval(y) - ey);
    ap_ku(kx); ap_ku(ky);
    dg_abs_mul(ex, ey, mx, my);
    dg_abs_mul(ex, dy, mx, ky * u);
    dg_abs_mul(dx, ey, kx * u, my);
    dg_abs_mul(dx, dy, kx * u, ky * u);
    dg_abs_mul(fval(x), fval(y), 1.1real, 1.1real);
    dg_expand(fval(x), fval(y), ex, ey, dx, dy);
    dg_abs_mul(kx * u, ky * u, 10.0real * u, 0.00001real);
    let (p, q) = (mx * ky, my * kx);
    let k0 = p + q + 0.001real;
    dg_dist(mx, ky, u); dg_dist(my, kx, u);
    assert((kx * u) * my == my * (kx * u)) by (nonlinear_arith);
    assert(p * u + q * u + 0.001real * u == k0 * u) by (nonlinear_arith) requires k0 == p + q + 0.001real;
    assert(p >= 0.0real) by (nonlinear_arith) requires p == mx * ky, mx >= 0.0real, ky >= 0.0real;
    assert(q >= 0.0real) by (nonlinear_arith) requires q == my * kx, my >= 0.0real, kx >= 0.0real;
    dg_mul(x, y);
    ap_round(fmul(x, y), fval(x) * fval(y), ex * ey, m, k0, k);
}

/// 1.0real / c for a literal c >= 12, with 1 / c <= m
proof fn ap_inv(c: f64, m: real)
    requires fin(c), 12.0real <= fval(c) <= 1000.0real, 1.0real <= m * fval(c), 0.0real <= m <= 1.0real,
    ensures ap(fdiv(1.0f64, c), 1.0real / fval(c), m, m + 0.001real),
{
    dg_lits(); dg_consts();
    let v = fval(c);
    assert(0.0real < 1.0real / v <= m) by (nonlinear_arith) requires 12.0real <= v, 1.0real <= m * v;
    dg_div(1.0f64, c);
    ap_round(fdiv(1.0f64, c), 1.0real / v, 1.0real / v, m, 0.0real, m + 0.001real);
}

// ---- the asymptotic series

/// the correction subtracted after ln(z), as a function of i = 1/w
spec fn dg_corr(i: real) -> real {
    let t = i * i;
    t * (1.0real / 12.0real - t * (1.0real / 120.0real - t * (1.0real / 252.0real - t * (1.0real / 240.0real - t * (1.0real / 132.0real)))))
}

/// the original's Horner evaluation of dg_corr
spec fn dg_corr_f(r: f64) -> f64 {
    let r2 = fmul(r, r);
    fmul(r2, fsub(fdiv(1.0f64, 12.0f64), fmul(r2, fsub(fdiv(1.0f64, 120.0f64), fmul(r2, fsub(fdiv(1.0f64, 252.0f64),
        fmul(r2, fsub(fdiv(1.0f64, 240.0f64), fmul(r2, fdiv(1.0f64, 132.0f64))))))))))
}

proof fn dg_corr_f_err(r: f64, i: real)
    requires ap(r, i, 0.091real, 1.0real),
    ensures ap(dg_corr_f(r), dg_corr(i), 0.0007real, 0.025real),
{
    dg_lits();
    ap_inv(12.0f64, 0.08334real); ap_inv(120.0f64, 0.00834real); ap_inv(252.0f64, 0.00397real); ap_inv(240.0f64, 0.00417real); ap_inv(132.0f64, 0.0076real);
    let t = i * i;
    let r2 = fmul(r, r);
    let (s3, s4, s5) = (fdiv(1.0f64, 12.0f64), fdiv(1.0f64, 120.0f64), fdiv(1.0f64, 252.0f64));
    let (s6, s7) = (fdiv(1.0f64, 240.0f64), fdiv(1.0f64, 132.0f64));
    ap_mul(r, r, i, i, 0.091real, 0.091real, 1.0real, 1.0real, 0.0083real, 0.2real);
    let e7 = t * (1.0real / 132.0real);
    let f7 = fmul(r2, s7);
    ap_mul(r2, s7, t, 1.0real / 132.0real, 0.0083real, 0.0076real, 0.2real, 0.0086real, 0.0001real, 0.004real);
    let e6 = 1.0real / 240.0real - e7;
    let f6 = fsub(s6, f7);
    ap_sub(s6, f7, 1.0real / 240.0real, e7, 0.00417real, 0.0001real, 0.00517real, 0.004real, 0.0043real, 0.015real);
    ap_mul(r2, f6, t, e6, 0.0083real, 0.0043real, 0.2real, 0.015real, 0.0001real, 0.004real);
    let e5 = 1.0real / 252.0real - t * e6;
    let f5 = fsub(s5, fmul(r2, f6));
    ap_sub(s5, fmul(r2, f6), 1.0real / 252.0real, t * e6, 0.00397real, 0.0001real, 0.00497real, 0.004real, 0.0041real, 0.015real);
    ap_mul(r2, f5, t, e5, 0.0083real, 0.0041real, 0.2real, 0.015real, 0.0001real, 0.004real);
    let e4 = 1.0real / 120.0real - t * e5;
    let f4 = fsub(s4, fmul(r2, f5));
    ap_sub(s4, fmul(r2, f5), 1.0real / 120.0real, t * e5, 0.00834real, 0.0001real, 0.00934real, 0.004real, 0.0085real, 0.025real);
    ap_mul(r2, f4, t, e4, 0.0083real, 0.0085real, 0.2real, 0.025real, 0.0001real, 0.005real);
    let e3 = 1.0real / 12.0real - t * e4;
    let f3 = fsub(s3, fmul(r2, f4));
    ap_sub(s3, fmul(r2, f4), 1.0real / 12.0real, t * e4, 0.08334real, 0.0001real, 0.08434real, 0.005real, 0.0835real, 0.18real);
    ap_mul(r2, f3, t, e3, 0.0083real, 0.0835real, 0.2real, 0.18real, 0.0007real, 0.025real);
}

/// ln, then the three final operations: |f - (l - s - h - q)|, where l is ln's (exact) value,
/// v approximates s, and the floats hf, qf approximate h, q
proof fn dg_combine(l: real, hf: real, a: real, v: real, b: real, qf: real, f: real, h: real, s: real, q: real, e: real)
    requires
        rabs(a - (l - hf)) <= U() * rabs(l - hf),
        rabs(b - (a - v)) <= U() * rabs(a - v),
        rabs(f - (b - qf)) <= U() * rabs(b - qf),
        rabs(hf - h) <= 0.6real * U(), rabs(h) <= 0.0455real, rabs(qf - q) <= 0.025real * U(), rabs(q) <= 0.0007real,
        rabs(v - s) <= e * U(), 0.0real <= s <= 100000000.0real, 0.0real <= e <= 1000000000.0real,
    ensures
        rabs(f - (l - s - h - q)) <= U() * (3.5real * rabs(l) + 2.01real * s + e + 1.0real),
{
    dg_consts();
    let u = U();
    let al = rabs(l);
    assert(e * u <= 0.00001real) by (nonlinear_arith) requires 0.0real <= e <= 1000000000.0real, 0.0real < u <= 0.000000000000001real;
    let (m1, m2, m3) = (rabs(l - hf), rabs(a - v), rabs(b - qf));
    dg_umul(m1); 
    assert(m1 <= al + 0.05real);
    dg_umul(m2);
    assert(m2 <= 1.0001real * al + s + 0.06real);
    dg_umul(m3);
    assert(m3 <= 1.0002real * al + 1.0001real * s + 0.07real);
    let m = m1 + m2 + m3;
    let c = 3.5real * al + 2.01real * s + 0.3real;
    assert(u * m1 + u * m2 + u * m3 == u * m) by (nonlinear_arith) requires m == m1 + m2 + m3;
    assert(u * m <= u * c) by (nonlinear_arith) requires m <= c, 0.0real < u;
    let g = 3.5real * al + 2.01real * s + e + 1.0real;
    assert(u * c + 0.625real * u + e * u <= u * g) by (nonlinear_arith) requires c + 0.625real + e <= g, 0.0real < u;
}

proof fn dg_umul(m: real)
    requires 0.0real <= m,
    ensures 0.0real <= U() * m <= 0.00001real * m,
{
    dg_consts();
    assert(0.0real <= U() * m <= 0.00001real * m) by (nonlinear_arith) requires 0.0real <= m, 0.0real < U() <= 0.00001real;
}

/// error of the original's last lines, from the state after the loop
proof fn dg_finish_err(res: f64, z: f64, i: real, s: real, e: real)
    requires fin(fln(z)), fin(res), ap(fdiv(1.0f64, z), i, 0.091real, 1.0real),
        rabs(-fval(res) - s) <= e * U(), 0.0real <= s <= 100000000.0real, 0.0real <= e <= 1000000000.0real,
    ensures ({
        let f = vdg_finish(res, z);
        let l = fval(fln(z));
        fin(f) && rabs(fval(f) - (l - s - 0.5real * i - dg_corr(i))) <= U() * (3.5real * rabs(l) + 2.01real * s + e + 1.0real)
    }),
{
    dg_lits(); dg_consts();
    let l = fln(z);
    let r = fdiv(1.0f64, z);
    lemma_rnd_repr(0.5f64);
    assert(ap(0.5f64, 0.5real, 0.5real, 0.0real));
    ap_mul(0.5f64, r, 0.5real, i, 0.5real, 0.091real, 0.0real, 1.0real, 0.0455real, 0.6real);
    dg_corr_f_err(r, i);
    let h = fmul(0.5f64, r);
    let q = dg_corr_f(r);
    ap_size(h, 0.5real * i, 0.0455real, 0.6real); ap_size(q, dg_corr(i), 0.0007real, 0.025real);
    lemma_fin_bound(l);
    dg_sub(l, h);
    let a = fsub(l, h);
    lemma_fin_bound(a);
    assert(e * U() <= 0.00001real) by (nonlinear_arith) requires 0.0real <= e <= 1000000000.0real, 0.0real < U() <= 0.000000000000001real;
    dg_add(res, a);
    let b = fadd(res, a);
    lemma_fin_bound(b);
    dg_sub(b, q);
    dg_combine(fval(l), fval(h), fval(a), -fval(res), fval(b), fval(q), fval(fsub(b, q)), 0.5real * i, s, dg_corr(i), e);
}

/// when ln(z) is not finite, the result is ln(z)
proof fn dg_nonfin(l: f64, h: f64, res: f64, q: f64)
    requires !fin(l), l == canon(l), fin(h), fin(res), fin(q),
    ensures fsub(fadd(res, fsub(l, h)), q) == l, fsub(fsub(fsub(l, h), res), q) == l,
{
    lemma_cnan();
    dg_nonfin_sub(l, h); dg_nonfin_sub(l, res); dg_nonfin_sub(l, q);
    lemma_res_add_exists(res, l);
    if !isnan(l) { lemma_inf_unique(radd(res, l), l); }
}
proof fn dg_nonfin_sub(l: f64, h: f64)
    requires !fin(l), l == canon(l), fin(h),
    ensures fsub(l, h) == l,
{
    lemma_cnan();
    lemma_res_sub_exists(l, h);
    if !isnan(l) { lemma_inf_unique(rsub(l, h), l); }
}
proof fn dg_canon_ln(z: f64) ensures fln(z) == canon(fln(z)) { lemma_cnan(); }

// ---- from the error estimates to the contract

/// the contract of digamma(y) for y >= 1e-6 (y = vdg_arg(x)), given ln's argument z
spec fn dg_main(y: f64, z: f64, s: f64) -> bool {
    &&& if cmp_le(12.0f64, y) { same(z, y) } else { rabs(fval(z) - (25 as real) / (2 as real)) <= (1 as real) / (2 as real) && fin(z) }
    &&& vdg_shifted(y, z)
    &&& if fin(fln(z)) { rabs(fval(s) - vdg_real(y, z)) <= vdg_err(y, z) && fin(s) } else { same(s, fln(z)) }
}

proof fn dg_near(d: real, k: nat, n: nat)
    requires n <= k, -0.5real < d - (n as real) < 0.5real,
    ensures vdg_near(d, k) == n,
    decreases k,
{
    if k > n { dg_near(d, (k - 1) as nat, n); }
}

proof fn dg_asym(w: real)
    requires w > 0.0real,
    ensures vdg_asym(w) == 0.5real * (1.0real / w) + dg_corr(1.0real / w),
{
    assert(1.0real / (w * w) == (1.0real / w) * (1.0real / w)) by (nonlinear_arith) requires w > 0.0real;
    assert(1.0real / (2.0real * w) == 0.5real * (1.0real / w)) by (nonlinear_arith) requires w > 0.0real;
}

proof fn dg_inv_pos(z: real, m: real)
    requires 0.0real < m <= z,
    ensures 0.0real < 1.0real / z <= 1.0real / m, z * (1.0real / z) == 1.0real,
{
    assert(0.0real < 1.0real / z <= 1.0real / m && z * (1.0real / z) == 1.0real) by (nonlinear_arith) requires 0.0real < m <= z;
}

/// |1/z - 1/w| <= c, where |z - w| <= d and d <= c z w
proof fn dg_inv_diff(z: real, w: real, d: real, c: real)
    requires 0.0real < z, 0.0real < w, rabs(z - w) <= d, d <= c * (z * w),
    ensures rabs(1.0real / z - 1.0real / w) <= c,
{
    let p = z * w;
    assert(p > 0.0real) by (nonlinear_arith) requires p == z * w, z > 0.0real, w > 0.0real;
    assert(1.0real / z - 1.0real / w == (w - z) / p) by (nonlinear_arith) requires p == z * w, z > 0.0real, w > 0.0real;
    let x = w - z;
    assert(-c <= x / p <= c) by (nonlinear_arith) requires p > 0.0real, -(c * p) <= x <= c * p;
}

/// the float 1/z against the real 1/w
proof fn dg_recip_tail(z: f64, w: real)
    requires fin(z), 12.0real <= fval(z), w > 0.0real, w == fval(z) || rabs(fval(z) - w) <= 95.0real * U(),
    ensures ap(fdiv(1.0f64, z), 1.0real / w, 0.091real, 1.0real),
{
    dg_lits(); dg_consts();
    let (u, zv) = (U(), fval(z));
    assert(w >= 11.9real);
    dg_inv_pos(zv, 12.0real); dg_inv_pos(w, 11.9real);
    assert(1.0real / 11.9real <= 0.091real);
    let c = 0.7real * u;
    let p = zv * w;
    if w != zv {
        assert(p >= 142.0real) by (nonlinear_arith) requires p == zv * w, zv >= 12.0real, w >= 11.9real;
        assert(95.0real * u <= c * p) by (nonlinear_arith) requires c == 0.7real * u, p >= 142.0real, u > 0.0real;
        dg_inv_diff(zv, w, 95.0real * u, c);
    }
    dg_div(1.0f64, z);
    ap_round(fdiv(1.0f64, z), 1.0real / zv, 1.0real / w, 0.091real, 0.7real, 1.0real);
}

/// what the tail gives: f is ln(z) - s - series(i), up to e units and the final roundings
spec fn dg_tail_ok(z: f64, i: real, s: real, e: real, f: f64) -> bool {
    let l = fval(fln(z));
    if fin(fln(z)) { fin(f) && rabs(fval(f) - (l - s - 0.5real * i - dg_corr(i))) <= U() * (3.5real * rabs(l) + 2.01real * s + e + 1.0real) }
    else { f == fln(z) }
}

proof fn dg_low(y: f64, n: nat, z: f64, f: f64, s: real, e: real)
    requires fin(y), 0.0000001real <= fval(y) < 12.0real, n <= 12, fin(z), 12.0real <= fval(z) <= 13.0real,
        rabs(fval(z) - (fval(y) + (n as real))) <= 95.0real * U(),
        s == vdg_recips(fval(y), n), s <= 1.0real / fval(y) + 3.1real, e <= 13.9real * (1.0real / fval(y)) + 52.0real,
        dg_tail_ok(z, 1.0real / (fval(y) + (n as real)), s, e, f),
    ensures dg_main(y, z, f),
{
    dg_lits(); dg_consts();
    let (u, yv) = (U(), fval(y));
    let w = yv + (n as real);
    dg_near(fval(z) - yv, 12, n);
    dg_asym(w);
    let l = rabs(fval(fln(z)));
    let p = 1.0real / yv;
    assert(p > 0.0real) by { dg_inv_pos(yv, 0.0000001real); }
    assert(4.0real / yv == 4.0real * p) by (nonlinear_arith) requires p == 1.0real / yv, yv > 0.0real;
    let g = 3.5real * l + 2.01real * s + e + 1.0real;
    let k = l + 4.0real * p + 15.0real;
    assert(u * g <= 4.0real * u * k) by (nonlinear_arith) requires g <= 4.0real * k, u > 0.0real;
}

proof fn dg_high(y: f64, f: f64)
    requires cmp_le(12.0f64, y), dg_tail_ok(y, if isinf(y) { 0.0real } else { 1.0real / fval(y) }, 0.0real, 0.0real, f),
    ensures dg_main(y, y, f), ap(fdiv(1.0f64, y), if isinf(y) { 0.0real } else { 1.0real / fval(y) }, 0.091real, 1.0real),
{
    dg_high_recip(y);
    dg_lits(); dg_consts();
    let u = U();
    dg_near(0.0real, 12, 0);
    assert(vdg_recips(fval(y), 0) == 0.0real);
    if !isinf(y) { dg_asym(fval(y)); }
    assert(dg_corr(0.0real) == 0.0real) by (nonlinear_arith);
    let l = rabs(fval(fln(y)));
    let g = 3.5real * l + 2.01real * 0.0real + 0.0real + 1.0real;
    let k = l + 1.0real;
    assert(u * g <= 4.0real * u * k) by (nonlinear_arith) requires g <= 4.0real * k, u > 0.0real;
}

proof fn dg_high_recip(y: f64)
    requires cmp_le(12.0f64, y),
    ensures ap(fdiv(1.0f64, y), if isinf(y) { 0.0real } else { 1.0real / fval(y) }, 0.091real, 1.0real),
{
    dg_lits(); dg_consts();
    if isinf(y) { lemma_res_div_exists(1.0f64, y); } else { dg_recip_tail(y, fval(y)); }
}

// ---- the recurrence

proof fn dg_recips_bounds(y: real, n: nat)
    requires 0.0real < y, n <= 12,
    ensures 0.0real <= vdg_recips(y, n), vdg_recips(y, n) <= (if n > 0 { 1.0real / y } else { 0.0real }) + dg_hh(n), dg_hh(n) <= 3.02real,
    decreases n,
{
    dg_hh_vals();
    if n > 0 {
        let m = (n - 1) as nat;
        dg_recips_bounds(y, m);
        dg_inv_pos(y + (m as real), if m == 0 { y } else { m as real });
    }
}

/// 1 + 1/2 + ... + 1/(n-1)
spec fn dg_hh(n: nat) -> real
    decreases n
{
    if n <= 1 { 0.0real } else { dg_hh((n - 1) as nat) + 1.0real / ((n - 1) as real) }
}

proof fn dg_hh_vals()
    ensures
        dg_hh(0) == 0.0real, dg_hh(1) == 0.0real,
        0.0real <= dg_hh(2) <= 1.00000real,
        0.0real <= dg_hh(3) <= 1.50000real,
        0.0real <= dg_hh(4) <= 1.83334real,
        0.0real <= dg_hh(5) <= 2.08334real,
        0.0real <= dg_hh(6) <= 2.28334real,
        0.0real <= dg_hh(7) <= 2.45001real,
        0.0real <= dg_hh(8) <= 2.59287real,
        0.0real <= dg_hh(9) <= 2.71787real,
        0.0real <= dg_hh(10) <= 2.82899real,
        0.0real <= dg_hh(11) <= 2.92899real,
        0.0real <= dg_hh(12) <= 3.01990real,
{
    assert(dg_hh(2) == dg_hh(1) + 1.0real / 1.0real);
    assert(dg_hh(3) == dg_hh(2) + 1.0real / 2.0real);
    assert(dg_hh(4) == dg_hh(3) + 1.0real / 3.0real);
    assert(dg_hh(5) == dg_hh(4) + 1.0real / 4.0real);
    assert(dg_hh(6) == dg_hh(5) + 1.0real / 5.0real);
    assert(dg_hh(7) == dg_hh(6) + 1.0real / 6.0real);
    assert(dg_hh(8) == dg_hh(7) + 1.0real / 7.0real);
    assert(dg_hh(9) == dg_hh(8) + 1.0real / 8.0real);
    assert(dg_hh(10) == dg_hh(9) + 1.0real / 9.0real);
    assert(dg_hh(11) == dg_hh(10) + 1.0real / 10.0real);
    assert(dg_hh(12) == dg_hh(11) + 1.0real / 11.0real);
}

// ---- putting the contract together

/// 1 - x for x < 0 is an argument on which the recurrence runs
proof fn dg_flip_arg(x: f64)
    requires cmp_lt(x, 0.0f64), !(isinf(x) && neg(x)),
    ensures fin(fsub(1.0f64, x)), fval(fsub(1.0f64, x)) >= 1.0real, !vdg_special(fsub(1.0f64, x)),
        vdg_arg(fsub(1.0f64, x)) == fsub(1.0f64, x), !cmp_lt(fsub(1.0f64, x), 0.0f64), cmp_lt(0.000001f64, fsub(1.0f64, x)),
{
    dg_lits(); dg_consts();
    lemma_fin_bound(x);
    dg_sub(1.0f64, x);
    lemma_rnd_int(1); lemma_rnd_mono(1.0real, 1.0real - fval(x));
}

/// the constants PI and NEG_INFINITY
proof fn dg_pi()
    ensures
        forall|a: f64| #[trigger] vstd::float::FloatBitsProperties::to_bits_spec(&a) == 0x4009_21fb_5444_2d18u64 ==> a == vdg_pi(),
        forall|a: f64| #[trigger] vstd::float::FloatBitsProperties::to_bits_spec(&a) == 0xfff0_0000_0000_0000u64 ==> a == vdg_neg_inf() && isinf(a) && neg(a) && !isnan(a),
{
    let (p, i) = (ax_bits_onto(0x4009_21fb_5444_2d18u64), ax_bits_onto(0xfff0_0000_0000_0000u64));
}

/// special inputs: the witnesses of the contract are vdg_arg(x) and vdg(x)
proof fn dg_special(x: f64)
    requires vdg_special(x),
    ensures vdg_shifted(vdg_arg(x), vdg_arg(x)), vdg_result(x, vdg(x)) == vdg(x),
{
    dg_near(0.0real, 12, 0);
    dg_consts();
}

/// PI / (-PI * x).tan(), as the code computes it, is vdg_reflect(x)
proof fn dg_reflect_eq(x: f64)
    ensures forall|np: f64, m: f64, t: f64, q: f64| canon(np) == fneg(vdg_pi()) && canon(m) == fmul(np, x) && canon(t) == #[trigger] ftan(m)
        && canon(q) == fdiv(vdg_pi(), t) ==> #[trigger] canon(q) == canon(vdg_reflect(x)) || #[trigger] fmul(np, x) != fmul(np, x) || #[trigger] fdiv(vdg_pi(), t) != fdiv(vdg_pi(), t),
{
    lemma_cnan();
}


// ---- relative errors of positive quantities, in units of U()

/// x approximates e > 0 with relative error at most k U
spec fn rel(x: f64, e: real, k: real) -> bool {
    fin(x) && rabs(fval(x) - e) <= (k * U()) * e && 0.0000000001real <= e <= 10000000000.0real && 0.0real <= k <= 20.0real
}

proof fn rel_exact(x: f64)
    requires fin(x), 0.0000000001real <= fval(x) <= 10000000000.0real,
    ensures rel(x, fval(x), 0.0real),
{ assert((0.0real * U()) * fval(x) == 0.0real) by (nonlinear_arith); }

proof fn rel_ku(k: real)
    requires 0.0real <= k <= 60.0real,
    ensures 0.0real <= k * U() <= 0.0000000001real,
{
    dg_consts();
    assert(0.0real <= k * U() <= 0.0000000001real) by (nonlinear_arith) requires 0.0real <= k <= 60.0real, 0.0real < U() <= 0.000000000000001real;
}

/// v is within k0 U e of e; o is v rounded
proof fn rel_round(o: f64, v: real, e: real, k0: real, k: real)
    requires fin(o), rabs(fval(o) - v) <= U() * rabs(v), rabs(v - e) <= (k0 * U()) * e, 0.0real <= k0, k0 + 1.001real <= k <= 20.0real,
        0.0000000001real <= e <= 10000000000.0real,
    ensures rel(o, e, k),
{
    rel_ku(k0); dg_consts();
    let u = U();
    let t = k0 * u;
    assert(0.0real <= t * e <= 0.0000000001real * e) by (nonlinear_arith) requires 0.0real <= t <= 0.0000000001real, e > 0.0real;
    assert(u * rabs(v) <= u * (1.001real * e)) by (nonlinear_arith) requires rabs(v) <= 1.001real * e, u > 0.0real;
    assert(t * e + u * (1.001real * e) == ((k0 + 1.001real) * u) * e) by (nonlinear_arith) requires t == k0 * u;
    let ue = u * e;
    assert(ue >= 0.0real) by (nonlinear_arith) requires ue == u * e, u > 0.0real, e > 0.0real;
    assert(((k0 + 1.001real) * u) * e <= (k * u) * e) by (nonlinear_arith) requires k0 + 1.001real <= k, ue == u * e, ue >= 0.0real;
}

proof fn rel_add(x: f64, y: f64, ex: real, ey: real, kx: real, ky: real, k: real)
    requires rel(x, ex, kx), rel(y, ey, ky), kx + 1.001real <= k <= 20.0real, ky + 1.001real <= k, ex + ey <= 10000000000.0real,
    ensures rel(fadd(x, y), ex + ey, k),
{
    rel_ku(kx); rel_ku(ky); dg_consts();
    let u = U();
    let m = k - 1.001real;
    assert((kx * u) * ex <= (m * u) * ex) by (nonlinear_arith) requires 0.0real <= kx <= m, u > 0.0real, ex > 0.0real;
    assert((ky * u) * ey <= (m * u) * ey) by (nonlinear_arith) requires 0.0real <= ky <= m, u > 0.0real, ey > 0.0real;
    assert((m * u) * ex + (m * u) * ey == (m * u) * (ex + ey)) by (nonlinear_arith);
    rel_ku(m);
    assert((m * u) * (ex + ey) <= 100.0real) by (nonlinear_arith) requires 0.0real <= m * u <= 0.0000000001real, 0.0real <= ex + ey <= 10000000000.0real;
    dg_add(x, y);
    rel_round(fadd(x, y), fval(x) + fval(y), ex + ey, m, k);
}

/// product of two relative perturbations
proof fn rel_prod(a: real, b: real, ea: real, eb: real, ta: real, tb: real)
    requires rabs(a - ea) <= ta * ea, rabs(b - eb) <= tb * eb, ea > 0.0real, eb > 0.0real, 0.0real <= ta <= 0.0000000001real, 0.0real <= tb <= 0.0000000001real,
    ensures rabs(a * b - ea * eb) <= (ta + 1.0001real * tb) * (ea * eb), a > 0.0real, b > 0.0real, ea * eb > 0.0real,
{
    let (da, db) = (a - ea, b - eb);
    let p = ea * eb;
    assert(p > 0.0real) by (nonlinear_arith) requires p == ea * eb, ea > 0.0real, eb > 0.0real;
    assert(ta * ea <= 0.0000000001real * ea) by (nonlinear_arith) requires ta <= 0.0000000001real, ea > 0.0real;
    assert(tb * eb <= 0.0000000001real * eb) by (nonlinear_arith) requires tb <= 0.0000000001real, eb > 0.0real;
    dg_expand(a, b, ea, eb, da, db);
    dg_abs_mul(da, eb, ta * ea, eb);
    dg_abs_mul(a, db, 1.0001real * ea, tb * eb);
    assert(a * db == ea * db + da * db) by (nonlinear_arith) requires da == a - ea;
    assert((ta * ea) * eb == ta * p) by (nonlinear_arith) requires p == ea * eb;
    assert((1.0001real * ea) * (tb * eb) == (1.0001real * tb) * p) by (nonlinear_arith) requires p == ea * eb;
    assert(ta * p + (1.0001real * tb) * p == (ta + 1.0001real * tb) * p) by (nonlinear_arith);
}

/// reciprocal of a relative perturbation
proof fn rel_inv(b: real, eb: real, tb: real)
    requires rabs(b - eb) <= tb * eb, eb > 0.0real, 0.0real <= tb <= 0.0000000001real,
    ensures b > 0.0real, 1.0real / eb > 0.0real, rabs(1.0real / b - 1.0real / eb) <= (1.0001real * tb) * (1.0real / eb),
{
    assert(tb * eb <= 0.0000000001real * eb) by (nonlinear_arith) requires tb <= 0.0000000001real, eb > 0.0real;
    dg_inv_pos(eb, eb);
    let i = 1.0real / eb;
    let c = (1.0001real * tb) * i;
    // tb eb <= c b eb, since b >= eb / 1.0001real
    assert(tb * (1.0001real * b) >= tb * eb) by (nonlinear_arith) requires 1.0001real * b >= eb, tb >= 0.0real;
    assert(c * (b * eb) == tb * (1.0001real * b)) by (nonlinear_arith) requires c == (1.0001real * tb) * i, eb * i == 1.0real;
    dg_inv_diff(b, eb, tb * eb, c);
}

proof fn rel_mul(x: f64, y: f64, ex: real, ey: real, kx: real, ky: real, k: real)
    requires rel(x, ex, kx), rel(y, ey, ky), kx + ky + 1.01real <= k <= 20.0real, 0.0000000001real <= ex * ey <= 10000000000.0real,
    ensures rel(fmul(x, y), ex * ey, k),
{
    rel_ku(kx); rel_ku(ky); dg_consts();
    let u = U();
    rel_prod(fval(x), fval(y), ex, ey, kx * u, ky * u);
    let (e, tb) = (ex * ey, ky * u);
    assert((kx * u + 1.0001real * tb) * e <= (kx * u + 1.0002real * tb) * e) by (nonlinear_arith) requires tb >= 0.0real, e > 0.0real;
    rel_scale(fval(x) * fval(y), ex * ey, kx, ky, k);
    dg_mul(x, y);
    rel_round(fmul(x, y), fval(x) * fval(y), ex * ey, k - 1.001real, k);
}

proof fn rel_scale(v: real, e: real, kx: real, ky: real, k: real)
    requires rabs(v - e) <= (kx * U() + 1.0002real * (ky * U())) * e, 0.0real <= kx, 0.0real <= ky, kx + ky + 1.01real <= k <= 20.0real, 0.0000000001real <= e <= 10000000000.0real,
    ensures rabs(v - e) <= ((k - 1.001real) * U()) * e, rabs(v) < OVF(), rabs(v) >= U() * U(), v > 0.0real,
{
    dg_consts();
    let u = U();
    let m = k - 1.001real;
    let t = kx * u + 1.0002real * (ky * u);
    assert(t == (kx + 1.0002real * ky) * u) by (nonlinear_arith) requires t == kx * u + 1.0002real * (ky * u);
    assert((kx + 1.0002real * ky) * u <= m * u) by (nonlinear_arith) requires kx + 1.0002real * ky <= m, u > 0.0real;
    assert(t * e <= (m * u) * e) by (nonlinear_arith) requires t <= m * u, e > 0.0real;
    rel_ku(m);
    assert((m * u) * e <= 0.0000000001real * e) by (nonlinear_arith) requires m * u <= 0.0000000001real, e > 0.0real;
    assert(u * u <= 0.00000000001real) by (nonlinear_arith) requires 0.0real < u <= 0.000000000000001real;
}

proof fn rel_div(x: f64, y: f64, ex: real, ey: real, kx: real, ky: real, k: real)
    requires rel(x, ex, kx), rel(y, ey, ky), kx + ky + 1.01real <= k <= 20.0real, 0.0000000001real <= ex / ey <= 10000000000.0real,
    ensures rel(fdiv(x, y), ex / ey, k),
{
    rel_ku(kx); rel_ku(ky); dg_consts();
    let u = U();
    let (a, b) = (fval(x), fval(y));
    rel_inv(b, ey, ky * u);
    let tb = 1.0001real * (ky * u);
    rel_prod_wide(a, 1.0real / b, ex, 1.0real / ey, kx * u, tb);
    assert(ex * (1.0real / ey) == ex / ey) by (nonlinear_arith) requires ey > 0.0real;
    assert(a * (1.0real / b) == a / b) by (nonlinear_arith) requires b > 0.0real;
    let e = ex / ey;
    assert((kx * u + 1.0001real * tb) * e <= (kx * u + 1.0002real * (ky * u) + 0.0001real * (ky * u)) * e) by (nonlinear_arith)
        requires tb == 1.0001real * (ky * u), ky * u >= 0.0real, e > 0.0real;
    let t = kx * u + 1.0003real * (ky * u);
    let m = k - 1.001real;
    assert(t == (kx + 1.0003real * ky) * u) by (nonlinear_arith) requires t == kx * u + 1.0003real * (ky * u);
    assert((kx + 1.0003real * ky) * u <= m * u) by (nonlinear_arith) requires kx + 1.0003real * ky <= m, u > 0.0real;
    assert(t * e <= (m * u) * e) by (nonlinear_arith) requires t <= m * u, e > 0.0real;
    rel_ku(m);
    assert((m * u) * e <= 0.0000000001real * e) by (nonlinear_arith) requires m * u <= 0.0000000001real, e > 0.0real;
    assert(u * u <= 0.00000000001real) by (nonlinear_arith) requires 0.0real < u <= 0.000000000000001real;
    dg_div(x, y);
    rel_round(fdiv(x, y), a / b, e, m, k);
}

proof fn rel_prod_wide(a: real, b: real, ea: real, eb: real, ta: real, tb: real)
    requires rabs(a - ea) <= ta * ea, rabs(b - eb) <= tb * eb, ea > 0.0real, eb > 0.0real, 0.0real <= ta <= 0.0000000001real, 0.0real <= tb <= 0.0000000002real,
    ensures rabs(a * b - ea * eb) <= (ta + 1.0001real * tb) * (ea * eb), ea * eb > 0.0real,
{
    let (da, db) = (a - ea, b - eb);
    let p = ea * eb;
    assert(p > 0.0real) by (nonlinear_arith) requires p == ea * eb, ea > 0.0real, eb > 0.0real;
    assert(ta * ea <= 0.0000000001real * ea) by (nonlinear_arith) requires ta <= 0.0000000001real, ea > 0.0real;
    dg_expand(a, b, ea, eb, da, db);
    dg_abs_mul(da, eb, ta * ea, eb);
    dg_abs_mul(a, db, 1.0001real * ea, tb * eb);
    assert(a * db == ea * db + da * db) by (nonlinear_arith) requires da == a - ea;
    assert((ta * ea) * eb == ta * p) by (nonlinear_arith) requires p == ea * eb;
    assert((1.0001real * ea) * (tb * eb) == (1.0001real * tb) * p) by (nonlinear_arith) requires p == ea * eb;
    assert(ta * p + (1.0001real * tb) * p == (ta + 1.0001real * tb) * p) by (nonlinear_arith);
}

// ---- the grouped reciprocals

proof fn cd_lits()
    ensures
        fin(2.0f64), fval(2.0f64) == 2.0real, fin(3.0f64), fval(3.0f64) == 3.0real, fin(4.0f64), fval(4.0f64) == 4.0real,
        fin(8.0f64), fval(8.0f64) == 8.0real, fin(10.0f64), fval(10.0f64) == 10.0real, fin(11.0f64), fval(11.0f64) == 11.0real,
{
    lit_two();
    assert(pow2(51) == 0x8_0000_0000_0000nat) by (compute_only);
    assert(pow2(50) == 0x4_0000_0000_0000nat) by (compute_only);
    assert(pow2(49) == 0x2_0000_0000_0000nat) by (compute_only);
    assert(((0x4008000000000000u64 >> 52u64) & 0x7ffu64) == 1024u64 && (0x4008000000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0x8000000000000u64) by (compute);
    dg_lit(3.0f64, 0x4008000000000000u64, 1024, 0x8000000000000, 51, 0x8_0000_0000_0000);
    assert(((0x4010000000000000u64 >> 52u64) & 0x7ffu64) == 1025u64 && (0x4010000000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
    dg_lit(4.0f64, 0x4010000000000000u64, 1025, 0, 50, 0x4_0000_0000_0000);
    assert(((0x4020000000000000u64 >> 52u64) & 0x7ffu64) == 1026u64 && (0x4020000000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0u64) by (compute);
    dg_lit(8.0f64, 0x4020000000000000u64, 1026, 0, 49, 0x2_0000_0000_0000);
    assert(((0x4024000000000000u64 >> 52u64) & 0x7ffu64) == 1026u64 && (0x4024000000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0x4000000000000u64) by (compute);
    dg_lit(10.0f64, 0x4024000000000000u64, 1026, 0x4000000000000, 49, 0x2_0000_0000_0000);
    assert(((0x4026000000000000u64 >> 52u64) & 0x7ffu64) == 1026u64 && (0x4026000000000000u64 & 0xF_FFFF_FFFF_FFFFu64) == 0x6000000000000u64) by (compute);
    dg_lit(11.0f64, 0x4026000000000000u64, 1026, 0x6000000000000, 49, 0x2_0000_0000_0000);
}

spec fn cd_s4(z: real) -> real { 1.0real / z + 1.0real / (z + 1.0real) + 1.0real / (z + 2.0real) + 1.0real / (z + 3.0real) }

/// recip_sum4, bit for bit
spec fn cd_rs4(z: f64) -> f64 {
    let a = fmul(z, fadd(z, 3.0f64));
    let b = fadd(a, 2.0f64);
    fdiv(fmul(fadd(fmul(2.0f64, z), 3.0f64), fadd(a, b)), fmul(a, b))
}

/// 1/z + 1/(z+1) + 1/(z+2) + 1/(z+3) == (2z+3) (1/(z(z+3)) + 1/((z+1)(z+2)))
proof fn cd_s4_eq(z: real, a: real, b: real)
    requires z > 0.0real, a == z * (z + 3.0real), b == a + 2.0real,
    ensures a > 0.0real, (2.0real * z + 3.0real) * (1.0real / a) + (2.0real * z + 3.0real) * (1.0real / b) == cd_s4(z),
{
    assert(a > 0.0real) by (nonlinear_arith) requires z > 0.0real, a == z * (z + 3.0real);
    let (z1, z2, z3) = (z + 1.0real, z + 2.0real, z + 3.0real);
    assert(b == z1 * z2) by (nonlinear_arith) requires b == a + 2.0real, a == z * (z + 3.0real), z1 == z + 1.0real, z2 == z + 2.0real;
    cd_pair(z, z3, a); cd_pair(z1, z2, b);
}

proof fn cd_pair(x: real, y: real, p: real)
    requires x > 0.0real, y > 0.0real, p == x * y,
    ensures (x + y) * (1.0real / p) == 1.0real / x + 1.0real / y,
{
    assert((x + y) * (1.0real / p) == 1.0real / x + 1.0real / y) by (nonlinear_arith) requires x > 0.0real, y > 0.0real, p == x * y;
}

proof fn cd_rs4_err(z: f64)
    requires fin(z), 0.0000001real <= fval(z) <= 8.0real,
    ensures fin(cd_rs4(z)), rabs(fval(cd_rs4(z)) - cd_s4(fval(z))) <= (9.12real * U()) * cd_s4(fval(z)), cd_s4(fval(z)) > 0.0real,
{
    cd_lits(); dg_consts();
    let zv = fval(z);
    let u = U();
    rel_exact(z); rel_exact(2.0f64); rel_exact(3.0f64);
    let z3 = fadd(z, 3.0f64);
    rel_add(z, 3.0f64, zv, 3.0real, 0.0real, 0.0real, 1.001real);
    let a0 = zv * (zv + 3.0real);
    assert(0.0000003real <= a0 <= 88.0real) by (nonlinear_arith) requires a0 == zv * (zv + 3.0real), 0.0000001real <= zv <= 8.0real;
    let a = fmul(z, z3);
    rel_mul(z, z3, zv, zv + 3.0real, 0.0real, 1.001real, 2.02real);
    let b = fadd(a, 2.0f64);
    rel_add(a, 2.0f64, a0, 2.0real, 2.02real, 0.0real, 3.03real);
    let b0 = a0 + 2.0real;
    let (av, bv) = (fval(a), fval(b));
    rel_ku(2.02real); rel_ku(3.03real);
    assert((2.02real * u) * a0 <= 0.0000000001real * a0) by (nonlinear_arith) requires 2.02real * u <= 0.0000000001real, a0 > 0.0real;
    assert((3.03real * u) * b0 <= 0.0000000001real * b0) by (nonlinear_arith) requires 3.03real * u <= 0.0000000001real, b0 > 0.0real;
    rel_exact(a); rel_exact(b);
    // numerator and denominator, from the floats a and b
    let t0 = 2.0real * zv + 3.0real;
    rel_mul(2.0f64, z, 2.0real, zv, 0.0real, 0.0real, 1.01real);
    let t = fadd(fmul(2.0f64, z), 3.0f64);
    rel_add(fmul(2.0f64, z), 3.0f64, 2.0real * zv, 3.0real, 1.01real, 0.0real, 2.02real);
    rel_add(a, b, av, bv, 0.0real, 0.0real, 1.001real);
    let n0 = t0 * (av + bv);
    let d0 = av * bv;
    assert(6.0real <= n0 <= 4000.0real) by (nonlinear_arith) requires n0 == t0 * (av + bv), 3.0real <= t0 <= 19.0real, 2.0real <= av + bv <= 200.0real;
    assert(0.0000004real <= d0 <= 9000.0real) by (nonlinear_arith) requires d0 == av * bv, 0.00000029real <= av <= 89.0real, 1.9real <= bv <= 91.0real;
    let n = fmul(t, fadd(a, b));
    rel_mul(t, fadd(a, b), t0, av + bv, 2.02real, 1.001real, 4.04real);
    let d = fmul(a, b);
    rel_mul(a, b, av, bv, 0.0real, 0.0real, 1.01real);
    let q0 = n0 / d0;
    assert(0.0001real <= q0 <= 10000000000.0real) by (nonlinear_arith) requires q0 == n0 / d0, 6.0real <= n0 <= 4000.0real, 0.0000004real <= d0 <= 9000.0real;
    rel_div(n, d, n0, d0, 4.04real, 1.01real, 6.07real);
    // the floats a and b against zv (zv + 3) and (zv + 1)(zv + 2)
    rel_inv(av, a0, 2.02real * u); rel_inv(bv, b0, 3.03real * u);
    let (ia, ib, ja, jb) = (1.0real / av, 1.0real / bv, 1.0real / a0, 1.0real / b0);
    cd_pair(av, bv, d0);
    assert(n0 / d0 == t0 * ((av + bv) * (1.0real / d0))) by (nonlinear_arith) requires n0 == t0 * (av + bv), d0 > 0.0real;
    assert(q0 == t0 * (ia + ib));
    let v = 3.031real * u;
    assert((1.0001real * (2.02real * u)) * ja <= v * ja) by (nonlinear_arith) requires v == 3.031real * u, u > 0.0real, ja > 0.0real;
    assert((1.0001real * (3.03real * u)) * jb <= v * jb) by (nonlinear_arith) requires v == 3.031real * u, u > 0.0real, jb > 0.0real;
    cd_s4_eq(zv, a0, b0);
    let s = cd_s4(zv);
    assert(s == t0 * (ja + jb)) by (nonlinear_arith) requires t0 * ja + t0 * jb == s;
    let j = ja + jb;
    assert(v * ja + v * jb == v * j) by (nonlinear_arith) requires j == ja + jb;
    dg_abs_mul(t0, (ia + ib) - j, t0, v * j);
    assert(t0 * ((ia + ib) - j) == q0 - s) by (nonlinear_arith) requires q0 == t0 * (ia + ib), s == t0 * j;
    assert(t0 * (v * j) == v * s) by (nonlinear_arith) requires s == t0 * j;
    assert(s > 0.0real) by (nonlinear_arith) requires s == t0 * j, t0 > 0.0real, j > 0.0real;
    rel_ku(6.07real); rel_ku(3.031real);
    let w = 6.07real * u;
    assert(v * s <= 0.0000000001real * s) by (nonlinear_arith) requires v <= 0.0000000001real, s > 0.0real;
    assert(w * q0 <= w * (1.0001real * s)) by (nonlinear_arith) requires q0 <= 1.0001real * s, w >= 0.0real;
    assert(w * (1.0001real * s) + v * s <= (9.12real * u) * s) by (nonlinear_arith) requires w == 6.07real * u, v == 3.031real * u, u > 0.0real, s > 0.0real;
    assert(fin(cd_rs4(z)));
}

// ---- the shift of digamma_pos

/// after n unit steps from y: z is within dz U of y + n, and sum within (a/y + c) U of the n reciprocals
#[verifier::opaque]
spec fn cd_st(y: real, n: nat, z: f64, sum: f64, dz: real, a: real, c: real) -> bool {
    &&& fin(z) && fin(sum) && n <= 12 && 0.0000001real <= y < 12.0real && 0.0real <= dz <= 95.0real && 0.0real <= a <= 20.0real && 0.0real <= c <= 100.0real
    &&& rabs(fval(z) - (y + (n as real))) <= dz * U()
    &&& rabs(fval(sum) - vdg_recips(y, n)) <= (a * (1.0real / y) + c) * U()
}

proof fn cd_weaken(y: real, n: nat, z: f64, sum: f64, dz: real, a: real, c: real, dz2: real, a2: real, c2: real)
    requires cd_st(y, n, z, sum, dz, a, c), dz <= dz2 <= 95.0real, a <= a2 <= 20.0real, c <= c2 <= 100.0real,
    ensures cd_st(y, n, z, sum, dz2, a2, c2), fin(z), fin(sum),
{
    reveal(cd_st);
    dg_consts();
    dg_inv_pos(y, 0.0000001real);
    let p = 1.0real / y;
    assert(dz * U() <= dz2 * U()) by (nonlinear_arith) requires dz <= dz2, U() > 0.0real;
    assert(a * p <= a2 * p) by (nonlinear_arith) requires a <= a2, p > 0.0real;
    let (g, g2) = (a * p + c, a2 * p + c2);
    assert(g * U() <= g2 * U()) by (nonlinear_arith) requires g <= g2, U() > 0.0real;
}

proof fn cd_start(y: f64)
    requires cmp_lt(0.000001f64, y), !cmp_le(12.0f64, y),
    ensures cd_st(fval(y), 0, y, 0.0f64, 0.0real, 0.0real, 0.0real), fin(y),
{
    reveal(cd_st);
    dg_lits(); dg_consts();
    assert(0.0real * U() == 0.0real);
    let p = 1.0real / fval(y);
    assert((0.0real * p + 0.0real) * U() == 0.0real) by (nonlinear_arith);
}

/// z + t for a small positive (or zero) integer t
proof fn cd_zadd(z: f64, t: f64, w: real, lo: int, hi: int, k: int, dz: real, dz2: real)
    requires fin(z), fin(t), fval(t) == (k as real), 0 <= lo <= hi <= 20, 0 <= k <= 20, (lo as real) <= fval(z) + (k as real) <= (hi as real),
        rabs(fval(z) - w) <= dz * U(), dz + (hi as real) <= dz2,
    ensures fin(fadd(z, t)), (lo as real) <= fval(fadd(z, t)) <= (hi as real), rabs(fval(fadd(z, t)) - (w + (k as real))) <= dz2 * U(),
{
    dg_consts();
    let u = U();
    let v = fval(z) + (k as real);
    dg_add(z, t);
    lemma_rnd_int(lo); lemma_rnd_int(hi);
    lemma_rnd_mono(lo as real, v); lemma_rnd_mono(v, hi as real);
    assert(u * v <= u * (hi as real)) by (nonlinear_arith) requires v <= (hi as real), u > 0.0real;
    assert(dz * u + u * (hi as real) <= dz2 * u) by (nonlinear_arith) requires dz + (hi as real) <= dz2, u > 0.0real;
}

/// adding the float g, close to m more reciprocals, to the sum
proof fn cd_acc(y: real, n: nat, m: nat, sum: f64, g: f64, gv: real, a: real, c: real, kg: real, lip: real, a2: real, c2: real)
    requires fin(sum), fin(g), n + m <= 12, 0.0000001real <= y < 12.0real, 0.0real <= a <= 19.0real, 0.0real <= c <= 100.0real, 0.0real <= kg <= 20.0real, 0.0real <= lip <= 20.0real,
        rabs(fval(sum) - vdg_recips(y, n)) <= (a * (1.0real / y) + c) * U(),
        rabs(fval(g) - gv) <= kg * U(),
        rabs(gv - (vdg_recips(y, n + m) - vdg_recips(y, n))) <= lip * U(),
        a + 1.0real <= a2, c + kg + lip + 3.04real <= c2,
    ensures fin(fadd(sum, g)), rabs(fval(fadd(sum, g)) - vdg_recips(y, n + m)) <= (a2 * (1.0real / y) + c2) * U(),
{
    dg_consts();
    dg_recips_bounds(y, n + m);
    dg_inv_pos(y, 0.0000001real);
    let u = U();
    let p = 1.0real / y;
    assert(1.0real / 0.0000001real == 10000000.0real);
    let e0 = a * p + c;
    let ap = a * p;
    assert(0.0real <= ap <= 200000000.0real) by (nonlinear_arith) requires ap == a * p, 0.0real <= a <= 19.0real, 0.0real < p <= 10000000.0real;
    let e = e0 + kg + lip;
    assert(e0 * u + kg * u + lip * u == e * u) by (nonlinear_arith) requires e == e0 + kg + lip;
    assert(0.0real <= e * u <= 0.001real) by (nonlinear_arith) requires 0.0real <= e <= 1000000000.0real, 0.0real < u <= 0.000000000000001real;
    let v = fval(sum) + fval(g);
    let s = vdg_recips(y, n + m);
    assert(rabs(v - s) <= e * u);
    dg_add(sum, g);
    let m1 = p + 3.03real;
    assert(u * rabs(v) <= u * m1) by (nonlinear_arith) requires rabs(v) <= m1, u > 0.0real;
    let e2 = a2 * p + c2;
    assert(a2 * p >= a * p + p) by (nonlinear_arith) requires a2 >= a + 1.0real, p > 0.0real;
    assert(e * u + u * m1 <= e2 * u) by (nonlinear_arith) requires e + m1 <= e2, u > 0.0real;
}

proof fn cd_recips4(y: real, n: nat)
    ensures vdg_recips(y, n + 4) - vdg_recips(y, n) == cd_s4(y + (n as real)), vdg_recips(y, n + 2) - vdg_recips(y, n) == 1.0real / (y + (n as real)) + 1.0real / (y + (n as real) + 1.0real),
        vdg_recips(y, n + 1) - vdg_recips(y, n) == 1.0real / (y + (n as real)),
{
    reveal_with_fuel(vdg_recips, 6);
    let w = y + (n as real);
    assert(y + ((n + 1) as real) == w + 1.0real);
    assert(y + ((n + 2) as real) == w + 2.0real);
    assert(y + ((n + 3) as real) == w + 3.0real);
    assert(vdg_recips(y, n + 1) == vdg_recips(y, n) + 1.0real / w);
    assert(vdg_recips(y, n + 2) == vdg_recips(y, n + 1) + 1.0real / (w + 1.0real));
    assert(vdg_recips(y, n + 3) == vdg_recips(y, n + 2) + 1.0real / (w + 2.0real));
    assert(vdg_recips(y, n + 4) == vdg_recips(y, n + 3) + 1.0real / (w + 3.0real));
}

/// |1/(z+j) - 1/(w+j)| <= c U when |z - w| <= d U
proof fn cd_lip(z: real, w: real, m: real, d: real, c: real)
    requires 1.0real <= m, m <= z, m - 0.001real <= w, rabs(z - w) <= d * U(), 0.0real <= c, d <= c * (m * (m - 0.001real)),
    ensures rabs(1.0real / z - 1.0real / w) <= c * U(),
{
    dg_consts();
    let u = U();
    let (q, zw) = (m * (m - 0.001real), z * w);
    assert(q <= zw) by (nonlinear_arith) requires q == m * (m - 0.001real), zw == z * w, 1.0real <= m <= z, m - 0.001real <= w;
    assert(d <= c * zw) by (nonlinear_arith) requires d <= c * q, q <= zw, c >= 0.0real;
    assert(d * u <= (c * zw) * u) by (nonlinear_arith) requires d <= c * zw, u > 0.0real;
    assert((c * zw) * u == (c * u) * zw) by (nonlinear_arith);
    dg_inv_diff(z, w, d * u, c * u);
}

/// first stride: y < 4
proof fn cd_block_a(y: f64)
    requires fin(y), 0.0000001real <= fval(y) < 4.0real,
    ensures ({
        let z = fadd(fadd(fadd(y, 1.0f64), 1.0f64), 2.0f64);
        cd_st(fval(y), 4, z, cd_rs4(y), 20.0real, 9.2real, 16.9real) && fin(z) && fin(cd_rs4(y)) && 4.0real <= fval(z) <= 8.0real && fin(fadd(y, 1.0f64)) && fin(fadd(fadd(y, 1.0f64), 1.0f64))
    }),
{
    reveal(cd_st);
    dg_lits(); cd_lits(); dg_consts();
    let yv = fval(y);
    let u = U();
    assert(0.0real * u == 0.0real);
    let z1 = fadd(y, 1.0f64);
    let z2 = fadd(z1, 1.0f64);
    cd_zadd(y, 1.0f64, yv, 1, 5, 1, 0.0real, 5.0real);
    cd_zadd(z1, 1.0f64, yv + 1.0real, 2, 6, 1, 5.0real, 11.0real);
    cd_zadd(z2, 2.0f64, yv + 2.0real, 4, 8, 2, 11.0real, 19.0real);
    assert(19.0real * u <= 20.0real * u);
    cd_rs4_err(y);
    cd_recips4(yv, 0);
    dg_inv_pos(yv, 0.0000001real); dg_inv_pos(yv + 1.0real, 1.0real); dg_inv_pos(yv + 2.0real, 2.0real); dg_inv_pos(yv + 3.0real, 3.0real);
    let s = cd_s4(yv);
    let p = 1.0real / yv;
    let b = 9.2real * p + 16.9real;
    assert((9.12real * u) * s <= b * u) by (nonlinear_arith) requires 9.12real * s <= b, u > 0.0real;
}

/// second stride: 4 <= z < 8
proof fn cd_block_b(y: real, n: nat, z: f64, sum: f64)
    requires cd_st(y, n, z, sum, 20.0real, 9.2real, 16.9real), n <= 4, 4.0real <= fval(z) < 8.0real,
    ensures cd_st(y, n + 4, fadd(z, 4.0f64), fadd(sum, cd_rs4(z)), 32.1real, 10.2real, 30.0real), fin(fadd(z, 4.0f64)), fin(fadd(sum, cd_rs4(z))), 8.0real <= fval(fadd(z, 4.0f64)) <= 12.0real, fin(cd_rs4(z)),
{
    reveal(cd_st);
    cd_lits(); dg_consts();
    let zv = fval(z);
    let u = U();
    let w = y + (n as real);
    cd_zadd(z, 4.0f64, w, 8, 12, 4, 20.0real, 32.1real);
    cd_rs4_err(z);
    cd_recips4(y, n);
    dg_inv_pos(zv, 4.0real); dg_inv_pos(zv + 1.0real, 5.0real); dg_inv_pos(zv + 2.0real, 6.0real); dg_inv_pos(zv + 3.0real, 7.0real);
    let s = cd_s4(zv);
    assert(s <= 0.7596real);
    assert((9.12real * u) * s <= 6.94real * u) by (nonlinear_arith) requires s <= 0.7596real, u > 0.0real;
    cd_lip(zv, w, 4.0real, 20.0real, 1.26real); cd_lip(zv + 1.0real, w + 1.0real, 5.0real, 20.0real, 0.81real);
    cd_lip(zv + 2.0real, w + 2.0real, 6.0real, 20.0real, 0.56real); cd_lip(zv + 3.0real, w + 3.0real, 7.0real, 20.0real, 0.41real);
    cd_acc(y, n, 4, sum, cd_rs4(z), s, 9.2real, 16.9real, 6.94real, 3.04real, 10.2real, 30.0real);
}

/// third stride: two steps if z < 10, none otherwise
spec fn cd_g2(z: f64, k: f64) -> f64 { fdiv(fmul(k, fadd(z, 0.5f64)), fmul(z, fadd(z, 1.0f64))) }

proof fn cd_block_c(y: real, n: nat, z: f64, sum: f64, k: f64, j: nat)
    requires cd_st(y, n, z, sum, 32.1real, 10.2real, 30.0real), n <= 8, 8.0real <= fval(z) < 12.0real,
        if fval(z) < 10.0real { k == 2.0f64 && j == 2 } else { k == 0.0f64 && j == 0 },
    ensures cd_st(y, n + j, fadd(z, k), fadd(sum, cd_g2(z, k)), 44.2real, 11.2real, 35.3real), fin(z), fin(fadd(z, k)), fin(fadd(sum, cd_g2(z, k))), 10.0real <= fval(fadd(z, k)) <= 12.0real, fin(cd_g2(z, k)),
{
    reveal(cd_st);
    dg_lits(); cd_lits(); dg_consts();
    let zv = fval(z);
    let u = U();
    let w = y + (n as real);
    cd_zadd(z, k, w, 10, 12, j as int, 32.1real, 44.2real);
    rel_exact(z); rel_exact(0.5f64); rel_exact(1.0f64); rel_exact(2.0f64);
    let (zh, z1) = (fadd(z, 0.5f64), fadd(z, 1.0f64));
    rel_add(z, 0.5f64, zv, 0.5real, 0.0real, 0.0real, 1.001real);
    rel_add(z, 1.0f64, zv, 1.0real, 0.0real, 0.0real, 1.001real);
    let d0 = zv * (zv + 1.0real);
    assert(72.0real <= d0 <= 156.0real) by (nonlinear_arith) requires d0 == zv * (zv + 1.0real), 8.0real <= zv <= 12.0real;
    rel_mul(z, z1, zv, zv + 1.0real, 0.0real, 1.001real, 2.02real);
    let d = fmul(z, z1);
    dg_inv_pos(zv, 8.0real); dg_inv_pos(zv + 1.0real, 9.0real);
    let gv = if j == 2 { 1.0real / zv + 1.0real / (zv + 1.0real) } else { 0.0real };
    if j == 2 {
        let n0 = 2.0real * (zv + 0.5real);
        rel_mul(2.0f64, zh, 2.0real, zv + 0.5real, 0.0real, 1.001real, 2.02real);
        cd_pair(zv, zv + 1.0real, d0);
        assert(n0 / d0 == n0 * (1.0real / d0)) by (nonlinear_arith) requires d0 > 0.0real;
        assert(n0 / d0 == gv);
        assert(gv >= 0.01real) by (nonlinear_arith) requires gv == n0 / d0, n0 >= 17.0real, 72.0real <= d0 <= 156.0real;
        rel_div(fmul(2.0f64, zh), d, n0, d0, 2.02real, 2.02real, 5.06real);
        assert((5.06real * u) * gv <= 1.2real * u) by (nonlinear_arith) requires gv <= 0.2362real, u > 0.0real;
        cd_recips4(y, n);
        cd_lip(zv, w, 8.0real, 32.1real, 0.51real); cd_lip(zv + 1.0real, w + 1.0real, 9.0real, 32.1real, 0.4real);
    } else {
        lemma_rnd_int(0);
        let hv = fval(zh);
        assert(0.0real * hv == 0.0real) by (nonlinear_arith);
        dg_mul(0.0f64, zh);
        assert(0.0real * u == 0.0real);
        rel_ku(2.02real);
        assert((2.02real * u) * d0 <= 1.0real) by (nonlinear_arith) requires 2.02real * u <= 0.0000000001real, 0.0real <= d0 <= 156.0real;
        let dv = fval(d);
        assert(0.0real / dv == 0.0real) by (nonlinear_arith) requires dv > 0.0real;
        dg_div(fmul(0.0f64, zh), d);
        assert(vdg_recips(y, n + j) == vdg_recips(y, n));
    }
    cd_acc(y, n, j, sum, cd_g2(z, k), gv, 10.2real, 30.0real, 1.2real, 0.92real, 11.2real, 35.3real);
}

/// last stride: two steps if z < 11, else one
spec fn cd_g1(z: f64, k: f64) -> f64 { fadd(fdiv(1.0f64, z), fdiv(k, fadd(z, 1.0f64))) }

proof fn cd_block_d(y: real, n: nat, z: f64, sum: f64, k: f64, j: nat)
    requires cd_st(y, n, z, sum, 44.2real, 11.2real, 35.3real), n <= 10, 10.0real <= fval(z) <= 12.0real,
        if fval(z) < 11.0real { k == 1.0f64 && j == 2 } else { k == 0.0f64 && j == 1 },
    ensures cd_st(y, n + j, fadd(z, fadd(1.0f64, k)), fadd(sum, cd_g1(z, k)), 57.3real, 12.2real, 40.1real), fin(fadd(z, fadd(1.0f64, k))), fin(fadd(sum, cd_g1(z, k))), 12.0real <= fval(fadd(z, fadd(1.0f64, k))) <= 13.0real,
        fin(cd_g1(z, k)), fin(fadd(1.0f64, k)),
{
    reveal(cd_st);
    dg_lits(); cd_lits(); dg_consts();
    let zv = fval(z);
    let u = U();
    let w = y + (n as real);
    lemma_rnd_int(j as int);
    dg_add(1.0f64, k);
    cd_zadd(z, fadd(1.0f64, k), w, 12, 13, j as int, 44.2real, 57.3real);
    rel_exact(z); rel_exact(1.0f64);
    let z1 = fadd(z, 1.0f64);
    rel_add(z, 1.0f64, zv, 1.0real, 0.0real, 0.0real, 1.001real);
    dg_inv_pos(zv, 10.0real); dg_inv_pos(zv + 1.0real, 11.0real);
    let (i0, i1) = (1.0real / zv, 1.0real / (zv + 1.0real));
    assert(i0 >= 0.05real && i1 >= 0.05real) by (nonlinear_arith) requires i0 == 1.0real / zv, i1 == 1.0real / (zv + 1.0real), 10.0real <= zv <= 12.0real;
    rel_div(1.0f64, z, 1.0real, zv, 0.0real, 0.0real, 1.01real);
    let q0 = fdiv(1.0f64, z);
    assert((1.01real * u) * i0 <= 0.102real * u) by (nonlinear_arith) requires i0 <= 0.1real, u > 0.0real;
    assert(ap(q0, i0, 0.1real, 0.102real));
    cd_lip(zv, w, 10.0real, 44.2real, 0.45real);
    cd_recips4(y, n);
    let q1 = fdiv(k, z1);
    let v1 = if j == 2 { i1 } else { 0.0real };
    if j == 2 {
        rel_div(1.0f64, z1, 1.0real, zv + 1.0real, 0.0real, 1.001real, 2.02real);
        assert((2.02real * u) * i1 <= 0.2real * u) by (nonlinear_arith) requires i1 <= 0.091real, u > 0.0real;
        cd_lip(zv + 1.0real, w + 1.0real, 11.0real, 44.2real, 0.37real);
    } else {
        lemma_rnd_int(0);
        rel_ku(1.001real);
        let t = 1.001real * u;
        assert(t * (zv + 1.0real) <= 1.0real) by (nonlinear_arith) requires 0.0real <= t <= 0.0000000001real, 0.0real <= zv + 1.0real <= 13.0real;
        let dv = fval(z1);
        assert(0.0real / dv == 0.0real) by (nonlinear_arith) requires dv > 0.0real;
        dg_div(0.0f64, z1);
        assert(0.2real * u >= 0.0real);
    }
    assert(ap(q1, v1, 0.091real, 0.2real));
    ap_add(q0, q1, i0, v1, 0.1real, 0.091real, 0.102real, 0.2real, 0.191real, 0.5real);
    cd_acc(y, n, j, sum, cd_g1(z, k), i0 + v1, 11.2real, 35.3real, 0.5real, 0.82real, 12.2real, 40.1real);
}

// ---- the series of the optimized code

spec fn cd_corr_f(i: f64) -> f64 {
    let r = fmul(i, i);
    fmul(r, fadd(fsub(fdiv(1.0f64, 12.0f64), fmul(r, fdiv(1.0f64, 120.0f64))),
        fmul(fmul(r, r), fadd(fsub(fdiv(1.0f64, 252.0f64), fmul(r, fdiv(1.0f64, 240.0f64))), fmul(fmul(r, r), fdiv(1.0f64, 132.0f64))))))
}

/// digamma_tail, bit for bit
spec fn cd_tail(z: f64, sum: f64) -> f64 {
    let i = fdiv(1.0f64, z);
    fsub(fsub(fsub(fln(z), fmul(0.5f64, i)), sum), cd_corr_f(i))
}

proof fn cd_corr_f_err(r: f64, i: real)
    requires ap(r, i, 0.091real, 1.0real),
    ensures ap(cd_corr_f(r), dg_corr(i), 0.0007real, 0.025real),
{
    dg_lits();
    ap_inv(12.0f64, 0.08334real); ap_inv(120.0f64, 0.00834real); ap_inv(252.0f64, 0.00397real); ap_inv(240.0f64, 0.00417real); ap_inv(132.0f64, 0.0076real);
    let t = i * i;
    let r2 = fmul(r, r);
    let (s3, s4, s5) = (fdiv(1.0f64, 12.0f64), fdiv(1.0f64, 120.0f64), fdiv(1.0f64, 252.0f64));
    let (s6, s7) = (fdiv(1.0f64, 240.0f64), fdiv(1.0f64, 132.0f64));
    let (c3, c4, c5, c6, c7) = (1.0real / 12.0real, 1.0real / 120.0real, 1.0real / 252.0real, 1.0real / 240.0real, 1.0real / 132.0real);
    ap_mul(r, r, i, i, 0.091real, 0.091real, 1.0real, 1.0real, 0.0083real, 0.2real);
    let r4 = fmul(r2, r2);
    ap_mul(r2, r2, t, t, 0.0083real, 0.0083real, 0.2real, 0.2real, 0.0001real, 0.006real);
    ap_mul(r2, s4, t, c4, 0.0083real, 0.00834real, 0.2real, 0.00934real, 0.0001real, 0.004real);
    let f3 = fsub(s3, fmul(r2, s4));
    ap_sub(s3, fmul(r2, s4), c3, t * c4, 0.08334real, 0.0001real, 0.08434real, 0.004real, 0.0835real, 0.18real);
    ap_mul(r2, s6, t, c6, 0.0083real, 0.00417real, 0.2real, 0.00517real, 0.0001real, 0.004real);
    let f5 = fsub(s5, fmul(r2, s6));
    ap_sub(s5, fmul(r2, s6), c5, t * c6, 0.00397real, 0.0001real, 0.00497real, 0.004real, 0.0041real, 0.015real);
    ap_mul(r4, s7, t * t, c7, 0.0001real, 0.0076real, 0.006real, 0.0086real, 0.0001real, 0.003real);
    let e5 = (c5 - t * c6) + (t * t) * c7;
    ap_add(f5, fmul(r4, s7), c5 - t * c6, (t * t) * c7, 0.0041real, 0.0001real, 0.015real, 0.003real, 0.0042real, 0.025real);
    let g5 = fadd(f5, fmul(r4, s7));
    ap_mul(r4, g5, t * t, e5, 0.0001real, 0.0042real, 0.006real, 0.025real, 0.0001real, 0.003real);
    let e3 = (c3 - t * c4) + (t * t) * e5;
    ap_add(f3, fmul(r4, g5), c3 - t * c4, (t * t) * e5, 0.0835real, 0.0001real, 0.18real, 0.003real, 0.0836real, 0.27real);
    ap_mul(r2, fadd(f3, fmul(r4, g5)), t, e3, 0.0083real, 0.0836real, 0.2real, 0.27real, 0.0007real, 0.025real);
    cd_estrin(t, c3, c4, c5, c6, c7);
}

proof fn cd_estrin(t: real, a: real, b: real, c: real, d: real, e: real)
    ensures (a - t * b) + (t * t) * ((c - t * d) + (t * t) * e) == a - t * (b - t * (c - t * (d - t * e))),
{
    let h = c - t * (d - t * e);
    assert((c - t * d) + (t * t) * e == h) by (nonlinear_arith) requires h == c - t * (d - t * e);
    assert((a - t * b) + (t * t) * h == a - t * (b - t * h)) by (nonlinear_arith);
}

proof fn cd_tail_err(z: f64, sum: f64, i: real, s: real, e: real)
    requires fin(fln(z)), fin(sum), ap(fdiv(1.0f64, z), i, 0.091real, 1.0real),
        rabs(fval(sum) - s) <= e * U(), 0.0real <= s <= 100000000.0real, 0.0real <= e <= 1000000000.0real,
    ensures dg_tail_ok(z, i, s, e, cd_tail(z, sum)),
{
    dg_lits(); dg_consts();
    let l = fln(z);
    let r = fdiv(1.0f64, z);
    assert(ap(0.5f64, 0.5real, 0.5real, 0.0real));
    ap_mul(0.5f64, r, 0.5real, i, 0.5real, 0.091real, 0.0real, 1.0real, 0.0455real, 0.6real);
    cd_corr_f_err(r, i);
    let h = fmul(0.5f64, r);
    let q = cd_corr_f(r);
    ap_size(h, 0.5real * i, 0.0455real, 0.6real); ap_size(q, dg_corr(i), 0.0007real, 0.025real);
    lemma_fin_bound(l);
    dg_sub(l, h);
    let a = fsub(l, h);
    lemma_fin_bound(a);
    assert(e * U() <= 0.00001real) by (nonlinear_arith) requires 0.0real <= e <= 1000000000.0real, 0.0real < U() <= 0.000000000000001real;
    dg_sub(a, sum);
    let b = fsub(a, sum);
    lemma_fin_bound(b);
    dg_sub(b, q);
    dg_combine(fval(l), fval(h), fval(a), fval(sum), fval(b), fval(q), fval(fsub(b, q)), 0.5real * i, s, dg_corr(i), e);
}

proof fn cd_tail_ok(z: f64, sum: f64, i: real, s: real, e: real)
    requires fin(sum), ap(fdiv(1.0f64, z), i, 0.091real, 1.0real),
        rabs(fval(sum) - s) <= e * U(), 0.0real <= s <= 100000000.0real, 0.0real <= e <= 1000000000.0real,
    ensures dg_tail_ok(z, i, s, e, cd_tail(z, sum)),
{
    if fin(fln(z)) { cd_tail_err(z, sum, i, s, e); } else {
        dg_lits(); dg_consts(); dg_canon_ln(z);
        let r = fdiv(1.0f64, z);
        assert(ap(0.5f64, 0.5real, 0.5real, 0.0real));
        ap_mul(0.5f64, r, 0.5real, i, 0.5real, 0.091real, 0.0real, 1.0real, 0.0455real, 0.6real);
        cd_corr_f_err(r, i);
        dg_nonfin(fln(z), fmul(0.5f64, r), sum, cd_corr_f(r));
    }
}

/// digamma_pos for x >= 12
proof fn cd_high(y: f64)
    requires cmp_le(12.0f64, y),
    ensures dg_main(y, y, cd_tail(y, 0.0f64)),
{
    dg_high_recip(y);
    dg_lits(); dg_consts();
    assert(0.0real * U() == 0.0real);
    let i = if isinf(y) { 0.0real } else { 1.0real / fval(y) };
    cd_tail_ok(y, 0.0f64, i, 0.0real, 0.0real);
    dg_high(y, cd_tail(y, 0.0f64));
}

/// digamma_pos for x < 12, after the strides
proof fn cd_low(y: f64, n: nat, z: f64, sum: f64)
    requires fin(y), cd_st(fval(y), n, z, sum, 57.3real, 12.2real, 40.1real), 12.0real <= fval(z) <= 13.0real,
    ensures dg_main(y, z, cd_tail(z, sum)),
{
    reveal(cd_st);
    dg_consts();
    let yv = fval(y);
    let p = 1.0real / yv;
    dg_recips_bounds(yv, n); dg_inv_pos(yv, 0.0000001real);
    assert(1.0real / 0.0000001real == 10000000.0real);
    let w = yv + (n as real);
    assert(57.3real * U() <= 95.0real * U());
    dg_recip_tail(z, w);
    let s = vdg_recips(yv, n);
    let e = 12.2real * p + 40.1real;
    cd_tail_ok(z, sum, 1.0real / w, s, e);
    dg_low(y, n, z, cd_tail(z, sum), s, e);
}

/// x > 1e-6 is its own argument, and not special
proof fn cd_direct(x: f64)
    requires cmp_lt(0.000001f64, x),
    ensures !vdg_special(x), vdg_arg(x) == x,
        forall|z: f64, s: f64| #[trigger] dg_main(x, z, s) ==> vdg_shifted(vdg_arg(x), z) && vdg_result(x, s) == s,
{
    dg_lits();
}

/// x < 0: what digamma_pos(1 - x) gives
proof fn cd_reflected(x: f64)
    requires cmp_lt(x, 0.0f64), !vdg_special(x),
    ensures
        cmp_lt(0.000001f64, fsub(1.0f64, x)), vdg_arg(x) == fsub(1.0f64, x),
        forall|z: f64, s: f64| #[trigger] dg_main(fsub(1.0f64, x), z, s) ==> vdg_shifted(vdg_arg(x), z) && vdg_result(x, s) == fadd(s, vdg_reflect(x)),
        forall|a: f64| #[trigger] canon(a) == fsub(1.0f64, x) ==> a == fsub(1.0f64, x),
{
    dg_flip_arg(x); lemma_cnan();
}

} // verus!

pub fn inv_digamma(x: f64) -> f64 {
    if x.is_nan() {
        return f64::NAN;
    }
    if x == f64::NEG_INFINITY {
        return 0.0;
    }
    if x == f64::INFINITY {
        return f64::INFINITY;
    }
    let mut y = x.exp();
    let mut i = 1.0;
    while i > 1e-15 {
        y += i * signum(x - digamma(y));
        i /= 2.0;
    }
    y
}

// modified signum that returns 0.0 if x == 0.0. Used
// by inv_digamma, may consider extracting into a public
// method
fn signum(x: f64) -> f64 {
    if x == 0.0 { 0.0 } else { x.signum() }
}

#[rustfmt::skip]
#[cfg(test)]
mod tests {
    use super::*;
    use crate::prec;

    use core::f64::consts;

    #[test]
    fn test_gamma() {
        assert!(gamma(f64::NAN).is_nan());
        prec::assert_abs_diff_eq!(
            gamma(1.000001e-35),
            9.9999900000099999900000099999899999522784235098567139293e+34,
            epsilon = 1e20
        );
        prec::assert_abs_diff_eq!(
            gamma(1.000001e-10),
            9.99998999943278432519738283781280989934496494539074049002e+9,
            epsilon = 1e-5
        );
        prec::assert_abs_diff_eq!(
            gamma(1.000001e-5),
            99999.32279432557746387178953902739303931424932435387031653234,
            epsilon = 1e-10
        );
        prec::assert_abs_diff_eq!(
            gamma(1.000001e-2),
            99.43248512896257405886134437203369035261893114349805309870831,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma(-4.8),
            -0.06242336135475955314181664931547009890495158793105543559676,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma(-1.5),
            2.363271801207354703064223311121526910396732608163182837618410,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma(-0.5),
            -3.54490770181103205459633496668229036559509891224477425642761,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma(1.0e-5 + 1.0e-16),
            99999.42279322556767360213300482199406241771308740302819426480,
            epsilon = 1e-9
        );
        prec::assert_abs_diff_eq!(
            gamma(0.1),
            9.513507698668731836292487177265402192550578626088377343050000,
            epsilon = 1e-14
        );
        assert_eq!(
            gamma(1.0 - 1.0e-14),
            1.000000000000005772156649015427511664653698987042926067639529
        );
        prec::assert_abs_diff_eq!(gamma(1.0), 1.0, epsilon = 1e-15);
        prec::assert_abs_diff_eq!(
            gamma(1.0 + 1.0e-14),
            0.99999999999999422784335098477029953441189552403615306268023,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            gamma(1.5),
            0.886226925452758013649083741670572591398774728061193564106903,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma(consts::PI / 2.0),
            0.890560890381539328010659635359121005933541962884758999762766,
            epsilon = 1e-15
        );
        assert_eq!(gamma(2.0), 1.0);
        prec::assert_abs_diff_eq!(
            gamma(2.5),
            1.329340388179137020473625612505858887098162092091790346160355,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(gamma(3.0), 2.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(
            gamma(consts::PI),
            2.288037795340032417959588909060233922889688153356222441199380,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma(3.5),
            3.323350970447842551184064031264647217745405230229475865400889,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(gamma(4.0), 6.0, epsilon = 1e-13);
        prec::assert_abs_diff_eq!(
            gamma(4.5),
            11.63172839656744892914422410942626526210891830580316552890311,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma(5.0 - 1.0e-14),
            23.99999999999963853175957637087420162718107213574617032780374,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(gamma(5.0), 24.0, epsilon = 1e-12);
        prec::assert_abs_diff_eq!(
            gamma(5.0 + 1.0e-14),
            24.00000000000036146824042363510111050137786752408660789873592,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma(5.5),
            52.34277778455352018114900849241819367949013237611424488006401,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma(10.1),
            454760.7514415859508673358368319076190405047458218916492282448,
            epsilon = 1e-7
        );
        prec::assert_abs_diff_eq!(
            gamma(150.0 + 1.0e-12),
            3.8089226376496421386707466577615064443807882167327097140e+260,
            epsilon = 1e248
        );
    }

    #[test]
    fn test_ln_gamma() {
        assert!(super::ln_gamma(f64::NAN).is_nan());
        assert_eq!(
            super::ln_gamma(1.000001e-35),
            80.59047725479209894029636783061921392709972287131139201585211
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(1.000001e-10),
            23.02584992988323521564308637407936081168344192865285883337793,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(1.000001e-5),
            11.51291869289055371493077240324332039045238086972508869965363,
            epsilon = 1e-14
        );
        assert_eq!(
            super::ln_gamma(1.000001e-2),
            4.599478872433667224554543378460164306444416156144779542513592
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(0.1),
            2.252712651734205959869701646368495118615627222294953765041739,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(1.0 - 1.0e-14),
            5.772156649015410852768463312546533565566459794933360600e-15,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(super::ln_gamma(1.0), 0.0, epsilon = 1e-15);
        prec::assert_abs_diff_eq!(
            super::ln_gamma(1.0 + 1.0e-14),
            -5.77215664901524635936177848990288632404978978079827014e-15,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(1.5),
            -0.12078223763524522234551844578164721225185272790259946836386,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(consts::PI / 2.0),
            -0.11590380084550241329912089415904874214542604767006895,
            epsilon = 1e-14
        );
        assert_eq!(super::ln_gamma(2.0), 0.0);
        prec::assert_abs_diff_eq!(
            super::ln_gamma(2.5),
            0.284682870472919159632494669682701924320137695559894729250145,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(3.0),
            f64_consts::LN_2,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(consts::PI),
            0.82769459232343710152957855845235995115350173412073715,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(3.5),
            1.200973602347074224816021881450712995770238915468157197042113,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(4.0),
            1.791759469228055000812477358380702272722990692183004705855374,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(4.5),
            2.453736570842442220504142503435716157331823510689763131380823,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(5.0 - 1.0e-14),
            3.178053830347930558470257283303394288448414225994179545985931,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(5.0),
            3.178053830347945619646941601297055408873990960903515214096734,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(5.0 + 1.0e-14),
            3.178053830347960680823625919312848824873279228348981287761046,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(5.5),
            3.957813967618716293877400855822590998551304491975006780729532,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(10.1),
            13.02752673863323795851370097886835481188051062306253294740504,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(150.0 + 1.0e-12),
            600.0094705553324354062157737572509902987070089159051628001813,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            super::ln_gamma(1.001e+7),
            1.51342135323817913130119829455205139905331697084416059779e+8,
            epsilon = 1e-13
        );
    }

    #[test]
    fn test_gamma_lr() {
        assert!(gamma_lr(f64::NAN, f64::NAN).is_nan());
        prec::assert_abs_diff_eq!(
            gamma_lr(0.1, 1.0),
            0.97587265627367222115949155252812057714751052498477013,
            epsilon = 1e-14
        );
        assert_eq!(
            gamma_lr(0.1, 2.0),
            0.99432617602018847196075251078067514034772764693462125
        );
        assert_eq!(
            gamma_lr(0.1, 8.0),
            0.99999507519205198048686442150578226823401842046310854
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(1.5, 1.0),
            0.42759329552912016600095238564127189392715996802703368,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(1.5, 2.0),
            0.73853587005088937779717792402407879809718939080920993,
            epsilon = 1e-15
        );
        assert_eq!(
            gamma_lr(1.5, 8.0),
            0.99886601571021467734329986257903021041757398191304284
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(2.5, 1.0),
            0.15085496391539036377410688601371365034788861473418704,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(2.5, 2.0),
            0.45058404864721976739416885516693969548484517509263197,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(2.5, 8.0),
            0.99315592607757956900093935107222761316136944145439676,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(5.5, 1.0),
            0.0015041182825838038421585211353488839717739161316985392,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(5.5, 2.0),
            0.030082976121226050615171484772387355162056796585883967,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(5.5, 8.0),
            0.85886911973294184646060071855669224657735916933487681,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(gamma_lr(100.0, 0.5), 0.0, epsilon = 1e-188);
        prec::assert_abs_diff_eq!(gamma_lr(100.0, 1.5), 0.0, epsilon = 1e-141);
        prec::assert_abs_diff_eq!(
            gamma_lr(100.0, 90.0),
            0.1582209891864301681049696996709105316998233457433473,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(100.0, 100.0),
            0.5132987982791486648573142565640291634709251499279450,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(100.0, 110.0),
            0.8417213299399129061982996209829688531933500308658222,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(gamma_lr(100.0, 200.0), 1.0, epsilon = 1e-14);
        assert_eq!(gamma_lr(500.0, 0.5), 0.0);
        assert_eq!(gamma_lr(500.0, 1.5), 0.0);
        prec::assert_abs_diff_eq!(gamma_lr(500.0, 200.0), 0.0, epsilon = 1e-70);
        prec::assert_abs_diff_eq!(
            gamma_lr(500.0, 450.0),
            0.0107172380912897415573958770655204965434869949241480,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(500.0, 500.0),
            0.5059471461707603580470479574412058032802735425634263,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_lr(500.0, 550.0),
            0.9853855918737048059548470006900844665580616318702748,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(gamma_lr(500.0, 700.0), 1.0, epsilon = 1e-15);
        assert_eq!(gamma_lr(1000.0, 10000.0), 1.0);
        assert_eq!(gamma_lr(1e+50, 1e+48), 0.0);
        assert_eq!(gamma_lr(1e+50, 1e+52), 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_lr_a_lower_bound() {
        gamma_lr(-1.0, 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_lr_a_upper_bound() {
        gamma_lr(f64::INFINITY, 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_lr_x_lower_bound() {
        gamma_lr(1.0, -1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_lr_x_upper_bound() {
        gamma_lr(1.0, f64::INFINITY);
    }

    #[test]
    fn test_checked_gamma_lr_a_lower_bound() {
        assert!(super::checked_gamma_lr(-1.0, 1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_lr_a_upper_bound() {
        assert!(super::checked_gamma_lr(f64::INFINITY, 1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_lr_x_lower_bound() {
        assert!(super::checked_gamma_lr(1.0, -1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_lr_x_upper_bound() {
        assert!(super::checked_gamma_lr(1.0, f64::INFINITY).is_err());
    }

    #[test]
    fn test_gamma_li() {
        assert!(gamma_li(f64::NAN, f64::NAN).is_nan());
        prec::assert_abs_diff_eq!(
            gamma_li(0.1, 1.0),
            9.2839720283798852469443229940217320532607158711056334,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_li(0.1, 2.0),
            9.4595297305559030536119885480983751098528458886962883,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_li(0.1, 8.0),
            9.5134608464704033372127589212547718314010339263844976,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_li(1.5, 1.0),
            0.37894469164098470380394366597039213790868855578083847,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            gamma_li(1.5, 2.0),
            0.65451037345177732033319477475056262302270310457635612,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_li(1.5, 8.0),
            0.88522195804210983776635107858848816480298923071075222,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_li(2.5, 1.0),
            0.20053759629003473411039172879412733941722170263949,
            epsilon = 1e-16
        );
        prec::assert_abs_diff_eq!(
            gamma_li(2.5, 2.0),
            0.59897957413602228465664030130712917348327070206302442,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            gamma_li(2.5, 8.0),
            1.3202422842943799358198434659248530581833764879301293,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_li(5.5, 1.0),
            0.078729729026968321691794205337720556329618007004848672,
            epsilon = 1e-16
        );
        prec::assert_abs_diff_eq!(
            gamma_li(5.5, 2.0),
            1.5746265342113649473739798668921124454837064926448459,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            gamma_li(5.5, 8.0),
            44.955595480196465884619737757794960132425035578313584,
            epsilon = 1e-12
        );
    }

    #[test]
    #[should_panic]
    fn test_gamma_li_a_lower_bound() {
        gamma_li(-1.0, 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_li_a_upper_bound() {
        gamma_li(f64::INFINITY, 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_li_x_lower_bound() {
        gamma_li(1.0, -1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_li_x_upper_bound() {
        gamma_li(1.0, f64::INFINITY);
    }

    #[test]
    fn test_checked_gamma_li_a_lower_bound() {
        assert!(super::checked_gamma_li(-1.0, 1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_li_a_upper_bound() {
        assert!(super::checked_gamma_li(f64::INFINITY, 1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_li_x_lower_bound() {
        assert!(super::checked_gamma_li(1.0, -1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_li_x_upper_bound() {
        assert!(super::checked_gamma_li(1.0, f64::INFINITY).is_err());
    }

    // TODO: precision testing could be more accurate, borrowed wholesale from Math.NET
    #[test]
    fn test_gamma_ur() {
        assert!(gamma_ur(f64::NAN, f64::NAN).is_nan());
        prec::assert_abs_diff_eq!(
            gamma_ur(0.1, 1.0),
            0.0241273437263277773829694356333550393309597428392044,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(0.1, 2.0),
            0.0056738239798115280392474892193248596522723530653781,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(0.1, 8.0),
            0.0000049248079480195131355784942177317659815795368919702,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(1.5, 1.0),
            0.57240670447087983399904761435872810607284003197297,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(1.5, 2.0),
            0.26146412994911062220282207597592120190281060919079,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(1.5, 8.0),
            0.0011339842897853226567001374209697895824260180869567,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(2.5, 1.0),
            0.84914503608460963622589311398628634965211138526581,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(2.5, 2.0),
            0.54941595135278023260583114483306030451515482490737,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(2.5, 8.0),
            0.0068440739224204309990606489277723868386305585456026,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(5.5, 1.0),
            0.9984958817174161961578414788646511160282260838683,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(5.5, 2.0),
            0.96991702387877394938482851522761264483794320341412,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(5.5, 8.0),
            0.14113088026705815353939928144330775342264083066512,
            epsilon = 1e-13
        );
        prec::assert_abs_diff_eq!(gamma_ur(100.0, 0.5), 1.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(gamma_ur(100.0, 1.5), 1.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(
            gamma_ur(100.0, 90.0),
            0.8417790108135698318950303003290894683001766542566526,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(100.0, 100.0),
            0.4867012017208513351426857434359708365290748500720549,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(100.0, 110.0),
            0.1582786700600870938017003790170311468066499691341777,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(gamma_ur(100.0, 200.0), 0.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(gamma_ur(500.0, 0.5), 1.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(gamma_ur(500.0, 1.5), 1.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(gamma_ur(500.0, 200.0), 1.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(
            gamma_ur(500.0, 450.0),
            0.9892827619087102584426041229344795034565130050758519,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(500.0, 500.0),
            0.4940528538292396419529520425587941967197264574365736,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma_ur(500.0, 550.0),
            0.0146144081262951940451529993099155334419383681297251,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(gamma_ur(500.0, 700.0), 0.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(gamma_ur(1000.0, 10000.0), 0.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(gamma_ur(1e+50, 1e+48), 1.0, epsilon = 1e-14);
        prec::assert_abs_diff_eq!(gamma_ur(1e+50, 1e+52), 0.0, epsilon = 1e-14);
    }

    #[test]
    #[should_panic]
    fn test_gamma_ur_a_lower_bound() {
        gamma_ur(-1.0, 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_ur_a_upper_bound() {
        gamma_ur(f64::INFINITY, 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_ur_x_lower_bound() {
        gamma_ur(1.0, -1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_ur_x_upper_bound() {
        gamma_ur(1.0, f64::INFINITY);
    }

    #[test]
    fn test_checked_gamma_ur_a_lower_bound() {
        assert!(super::checked_gamma_ur(-1.0, 1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_ur_a_upper_bound() {
        assert!(super::checked_gamma_ur(f64::INFINITY, 1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_ur_x_lower_bound() {
        assert!(super::checked_gamma_ur(1.0, -1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_ur_x_upper_bound() {
        assert!(super::checked_gamma_ur(1.0, f64::INFINITY).is_err());
    }

    #[test]
    fn test_gamma_ui() {
        assert!(gamma_ui(f64::NAN, f64::NAN).is_nan());
        prec::assert_abs_diff_eq!(
            gamma_ui(0.1, 1.0),
            0.2295356702888460382790772147651768201739736396141314,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(0.1, 2.0),
            0.053977968112828232195991347726857391060870217694027,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(0.1, 8.0),
            0.000046852198327948595220974570460669512682180005810156,
            epsilon = 1e-19
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(1.5, 1.0),
            0.50728223381177330984514007570018045349008617228036,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(1.5, 2.0),
            0.23171655200098069331588896692000996837607162348484,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(1.5, 8.0),
            0.0010049674106481758827326630820844265957854973504417,
            epsilon = 1e-17
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(2.5, 1.0),
            1.1288027918891022863632338837117315476809403894523,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(2.5, 2.0),
            0.73036081404311473581698531119872971361489139002877,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(2.5, 8.0),
            0.0090981038847570846537821465810058289147856041616617,
            epsilon = 1e-17
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(5.5, 1.0),
            52.264048055526551859457214287080473123160514369109,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(5.5, 2.0),
            50.768151250342155233775028625526081234006425883469,
            epsilon = 1e-12
        );
        prec::assert_abs_diff_eq!(
            gamma_ui(5.5, 8.0),
            7.3871823043570542965292707346232335470650967978006,
            epsilon = 1e-13
        );
    }

    #[test]
    #[should_panic]
    fn test_gamma_ui_a_lower_bound() {
        gamma_ui(-1.0, 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_ui_a_upper_bound() {
        gamma_ui(f64::INFINITY, 1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_ui_x_lower_bound() {
        gamma_ui(1.0, -1.0);
    }

    #[test]
    #[should_panic]
    fn test_gamma_ui_x_upper_bound() {
        gamma_ui(1.0, f64::INFINITY);
    }

    #[test]
    fn test_checked_gamma_ui_a_lower_bound() {
        assert!(super::checked_gamma_ui(-1.0, 1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_ui_a_upper_bound() {
        assert!(super::checked_gamma_ui(f64::INFINITY, 1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_ui_x_lower_bound() {
        assert!(super::checked_gamma_ui(1.0, -1.0).is_err());
    }

    #[test]
    fn test_checked_gamma_ui_x_upper_bound() {
        assert!(super::checked_gamma_ui(1.0, f64::INFINITY).is_err());
    }

    // TODO: precision testing could be more accurate
    #[test]
    fn test_digamma() {
        assert!(super::digamma(f64::NAN).is_nan());
        prec::assert_abs_diff_eq!(
            super::digamma(-1.5),
            0.70315664064524318722569033366791109947350706200623256,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(-0.5),
            0.036489973978576520559023667001244432806840395339565891,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(0.1),
            -10.423754940411076232100295314502760886768558023951363,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(1.0),
            -0.57721566490153286060651209008240243104215933593992359,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(1.5),
            0.036489973978576520559023667001244432806840395339565888,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(consts::PI / 2.0),
            0.10067337642740238636795561404029690452798358068944001,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(2.0),
            0.42278433509846713939348790991759756895784066406007641,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(2.5),
            0.70315664064524318722569033366791109947350706200623255,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(3.0),
            0.92278433509846713939348790991759756895784066406007641,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(consts::PI),
            0.97721330794200673329206948640618234364083460999432603,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(3.5),
            1.1031566406452431872256903336679110994735070620062326,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(4.0),
            1.2561176684318004727268212432509309022911739973934097,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(4.5),
            1.3888709263595289015114046193821968137592213477205183,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(5.0),
            1.5061176684318004727268212432509309022911739973934097,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(5.5),
            1.6110931485817511237336268416044190359814435699427405,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::digamma(10.1),
            2.2622143570941481235561593642219403924532310597356171,
            epsilon = 1e-14
        );
    }

    #[test]
    fn test_digamma_near_negative_integer_is_finite() {
        assert!(super::digamma(-1.0 + 5e-10).is_finite());
    }

    #[test]
    fn test_inv_digamma() {
        assert!(super::inv_digamma(f64::NAN).is_nan());
        assert_eq!(super::inv_digamma(f64::NEG_INFINITY), 0.0);
        prec::assert_abs_diff_eq!(
            super::inv_digamma(-10.423754940411076232100295314502760886768558023951363),
            0.1,
            epsilon = 1e-15
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(-0.57721566490153286060651209008240243104215933593992359),
            1.0,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(0.036489973978576520559023667001244432806840395339565888),
            1.5,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(0.10067337642740238636795561404029690452798358068944001),
            consts::PI / 2.0,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(0.42278433509846713939348790991759756895784066406007641),
            2.0,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(0.70315664064524318722569033366791109947350706200623255),
            2.5,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(0.92278433509846713939348790991759756895784066406007641),
            3.0,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(0.97721330794200673329206948640618234364083460999432603),
            consts::PI,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(1.1031566406452431872256903336679110994735070620062326),
            3.5,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(1.2561176684318004727268212432509309022911739973934097),
            4.0,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(1.3888709263595289015114046193821968137592213477205183),
            4.5,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(1.5061176684318004727268212432509309022911739973934097),
            5.0,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(1.6110931485817511237336268416044190359814435699427405),
            5.5,
            epsilon = 1e-14
        );
        prec::assert_abs_diff_eq!(
            super::inv_digamma(2.2622143570941481235561593642219403924532310597356171),
            10.1,
            epsilon = 1e-13
        );
    }

    #[test]
    fn test_error_is_sync_send() {
        fn assert_sync_send<T: Sync + Send>() {}
        assert_sync_send::<GammaFuncError>();
    }
}


// ---- vopt harness (test-only; not part of the optimized code) ----
#[cfg(test)]
#[allow(dead_code, unused_imports, unused_mut, unused_variables, clippy::all)]
mod vopt_harness {
    use super::*;

    /// splitmix64: deterministic, dependency-free.
    pub struct VoptRng(u64);
    impl VoptRng {
        pub fn new(seed: u64) -> Self { VoptRng(seed ^ 0x9E37_79B9_7F4A_7C15) }
        pub fn next_u64(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
        pub fn below(&mut self, n: u64) -> u64 { if n == 0 { 0 } else { self.next_u64() % n } }
        /// Mostly random, often an edge value (0, 1, MAX, powers of two and their neighbours).
        pub fn edgy_u64(&mut self) -> u64 {
            match self.below(8) {
                0 => 0,
                1 => u64::MAX,
                2 => 1,
                3 => 1u64 << self.below(64),
                4 => (1u64 << self.below(64)).wrapping_sub(1),
                _ => self.next_u64(),
            }
        }
        pub fn bytes(&mut self, n: usize) -> Vec<u8> { (0..n).map(|_| self.next_u64() as u8).collect() }
    }

    // vopt:harness:begin
    // One call of the workload evaluates digamma on a small batch of independent arguments, as
    // the Dirichlet / Beta / Gamma entropies do with their shape parameters. (A batch also keeps
    // the benchmark's input set too large for the branch predictor to memorise.)
    type VoptIn = Vec<f64>;
    type VoptOut = Vec<f64>;

    fn vopt_pre(_x: &VoptIn) -> bool { true }

    fn vopt_unit(rng: &mut VoptRng) -> f64 { (rng.next_u64() >> 11) as f64 / (1u64 << 53) as f64 }

    fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn {
        if realistic {
            return (0..64)
                .map(|_| match rng.below(8) {
                    // half degrees of freedom (Chi, Student's t)
                    0 => (1 + rng.below(40)) as f64 / 2.0,
                    // harmonic(t) = gamma + digamma(t + 1)
                    1 => (2 + rng.below(20)) as f64,
                    // shape parameters, log-uniform in 0.1..20
                    _ => 0.1 * 200f64.powf(vopt_unit(rng)),
                })
                .collect();
        }
        let n = 1 + rng.below(8);
        (0..n)
            .map(|_| match rng.below(12) {
                0 => [
                    0.0, -0.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY, f64::MAX, f64::MIN,
                    f64::MIN_POSITIVE, 5e-324, 1e-6, 1.0000000000000002e-6, -1e-300,
                ][rng.below(12) as usize],
                // a few ulps around an integer: decides how many shift steps are taken
                1 | 2 => f64::from_bits(((1 + rng.below(14)) as f64).to_bits() + rng.below(9) - 4),
                3 => -(rng.below(30) as f64),
                4 | 5 => -30.0 * vopt_unit(rng),
                // tiny, across the 1e-6 cutoff
                6 => 1e-9 * 1e6f64.powf(vopt_unit(rng)),
                // large
                7 => 10f64.powf(1.0 + 299.0 * vopt_unit(rng)),
                8 => (1 + rng.below(1 << 20)) as f64,
                _ => 14.0 * vopt_unit(rng),
            })
            .collect()
    }

    fn vopt_run(x: &mut VoptIn) -> VoptOut { x.iter().map(|&v| super::digamma(v)).collect() }
    // vopt:harness:end

    /// Outputs of the region on fixed inputs, one line per case (compared between the original
    /// and the candidate by the orchestrator).
    #[test]
    fn vopt_dump() {
        use std::io::Write;
        let n: usize = std::env::var("VOPT_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(5000);
        let path = std::env::var("VOPT_DUMP").expect("VOPT_DUMP");
        let mut f = std::io::BufWriter::new(std::fs::File::create(&path).unwrap());
        let mut rng = VoptRng::new(0x00C0_FFEE);
        for i in 0..n {
            let x: VoptIn = vopt_gen(&mut rng, i % 2 == 0);
            if !vopt_pre(&x) {
                panic!("VOPT_BAD_INPUT case {i}: vopt_gen produced an input that violates vopt_pre: {:?}", x);
            }
            let mut y = x.clone();
            let out: VoptOut = vopt_run(&mut y);
            let mut line = format!("{:?}", out);
            if line.len() > 4000 { line.truncate(4000); }
            writeln!(f, "case {i} in={:?}", x).unwrap();
            writeln!(f, "case {i} out={line}").unwrap();
        }
        println!("VOPT_DUMP_OK {{\"cases\": {n}}}");
    }

    #[test]
    fn vopt_bench1() {
        let mut rng = VoptRng::new(0x0BE7_C400);
        let n: usize = std::env::var("VOPT_BENCH_N").ok().and_then(|s| s.parse().ok()).unwrap_or(256);
        let rounds: usize = std::env::var("VOPT_BENCH_ROUNDS").ok().and_then(|s| s.parse().ok()).unwrap_or(11);
        let inputs: Vec<VoptIn> = (0..n).map(|_| vopt_gen(&mut rng, true)).collect();
        let mut samples = vec![];
        let mut passes: usize = 1;
        for r in 0..rounds + 2 {
            loop {
                let mut copies: Vec<Vec<VoptIn>> = (0..passes).map(|_| inputs.to_vec()).collect();
                let t = std::time::Instant::now();
                for xs in copies.iter_mut() {
                    for x in xs.iter_mut() {
                        std::hint::black_box(vopt_run(std::hint::black_box(x)));
                    }
                }
                let el = t.elapsed();
                if el.as_micros() < 2000 && passes < (1 << 16) { passes *= 2; continue; }
                if r >= 2 { samples.push(el.as_nanos() as f64 / (passes * inputs.len().max(1)) as f64); }
                break;
            }
        }
        samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("VOPT_BENCH1 {{\"ns\": {:.4}, \"min\": {:.4}, \"n\": {n}, \"rounds\": {rounds}}}", samples[samples.len() / 2], samples[0]);
    }
}
