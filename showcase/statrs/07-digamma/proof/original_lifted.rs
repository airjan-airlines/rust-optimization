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
    decreases (if cmp_lt(x, 0.0f64) { 1nat } else { 0nat }),
{
    broadcast use {auto_add, auto_sub, auto_mul, auto_div, auto_neg, auto_cnan, auto_canon, ax_eq, ax_lt, ax_le, ax_ge};
    let c = 12.0;
    let d1 = vopt_fneg(0.57721566490153286);
    let d2 = 1.6449340668482264365;
    let s = 1e-6;
    let s3 = 1.0 / 12.0;
    let s4 = 1.0 / 120.0;
    let s5 = 1.0 / 252.0;
    let s6 = 1.0 / 240.0;
    let s7 = 1.0 / 132.0;

    proof { dg_pi(); }
    if x == f64::NEG_INFINITY || x.is_nan() {
        proof {
            dg_pi();
            dg_special(x);
        }
        return f64::NAN;
    }
    if x <= 0.0 && x.floor() == x {
        proof {
            dg_pi();
            dg_special(x);
        }
        return f64::NEG_INFINITY;
    }
    if x < 0.0 {
        proof {
            dg_pi();
            dg_flip_arg(x);
            dg_reflected(x);
            dg_reflect_eq(x);
        }
        return digamma(1.0 - x) + f64_consts::PI / (vopt_fneg(f64_consts::PI) * x).tan();
    }
    if x <= s {
        proof { dg_special(x); }
        return d1 - 1.0 / x + d2 * x;
    }

    let mut result = 0.0;
    let mut z = x;
    let ghost mut n: nat = 0;
    proof { dg_lits(); dg_loop_start(x); }
    while z < c
        invariant c == 12.0f64, dg_loop_inv(x, n, z, result),
        decreases 12 - n,
    {
        broadcast use {auto_add, auto_sub, auto_mul, auto_div, auto_neg, auto_cnan, auto_canon, ax_eq, ax_lt, ax_le, ax_ge};
        proof {
            dg_loop_step(x, n, z, result);
            n = n + 1;
        }
        result -= 1.0 / z;
        z += 1.0;
    }
    let ghost res0 = result;
    proof { dg_loop_done(x, n, z, res0); }

    if z >= c {
        let mut r = 1.0 / z;
        result += z.ln() - 0.5 * r;
        r *= r;

        result -= r * (s3 - r * (s4 - r * (s5 - r * (s6 - r * s7))));
    }
    proof { assert(canon(result) == vdg_finish(res0, z)); }
    result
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

// ---- the original's loop

/// bound (in units of U) on |z - (y + n)| after n steps
spec fn dg_dd(y: real, n: nat) -> real
    decreases n
{
    if n == 0 { 0.0real } else { dg_dd(y, (n - 1) as nat) + y + (n as real) + 0.01real }
}
/// bound (in units of U) on the constant part of the error of the accumulated sum after n steps
spec fn dg_cc(n: nat) -> real
    decreases n
{
    if n == 0 { 0.0real } else if n == 1 { 0.02real } else { dg_cc((n - 1) as nat) + dg_hh(n) + 1.0real / ((n - 1) as real) + 1.04real }
}

proof fn dg_dd_closed(y: real, n: nat)
    ensures dg_dd(y, n) == (n as real) * y + 0.5real * ((n as real) * (n as real)) + 0.51real * (n as real),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        dg_dd_closed(y, m);
        let (r, q) = (n as real, m as real);
        assert(r * y == q * y + y) by (nonlinear_arith) requires r == q + 1.0real;
        assert(r * r == q * q + 2.0real * q + 1.0real) by (nonlinear_arith) requires r == q + 1.0real;
    } else {
        assert(0.0real * y == 0.0real);
    }
}

proof fn dg_dd_bounds(y: real, n: nat)
    requires 0.0real <= y, n <= 12, n > 0 ==> y + (n as real) <= 13.01real,
    ensures 0.0real <= dg_dd(y, n) <= 91.0real, dg_dd(y, n) <= 1.02real * ((n as real) * (y + (n as real))),
{
    dg_dd_closed(y, n);
    let r = n as real;
    let (ry, rr) = (r * y, r * r);
    assert(r * (y + r) == ry + rr) by (nonlinear_arith) requires ry == r * y, rr == r * r;
    assert(ry >= 0.0real) by (nonlinear_arith) requires ry == r * y, r >= 0.0real, y >= 0.0real;
    if n > 0 {
        assert(rr >= r) by (nonlinear_arith) requires rr == r * r, r >= 1.0real;
        assert(ry <= 13.01real * r - rr) by (nonlinear_arith) requires ry == r * y, rr == r * r, y + r <= 13.01real, r >= 1.0real;
        assert(rr >= 24.0real * r - 144.0real) by (nonlinear_arith) requires rr == r * r;
    }
}

proof fn dg_cc_bounds(n: nat)
    requires n <= 12,
    ensures 0.0real <= dg_cc(n) <= 40.0real,
{
    dg_hh_vals();
    assert(dg_cc(0) == 0.0real && dg_cc(1) == 0.02real);
    assert(dg_cc(2) == dg_cc(1) + dg_hh(2) + 1.0real / 1.0real + 1.04real);
    assert(dg_cc(3) == dg_cc(2) + dg_hh(3) + 1.0real / 2.0real + 1.04real);
    assert(dg_cc(4) == dg_cc(3) + dg_hh(4) + 1.0real / 3.0real + 1.04real);
    assert(dg_cc(5) == dg_cc(4) + dg_hh(5) + 1.0real / 4.0real + 1.04real);
    assert(dg_cc(6) == dg_cc(5) + dg_hh(6) + 1.0real / 5.0real + 1.04real);
    assert(dg_cc(7) == dg_cc(6) + dg_hh(7) + 1.0real / 6.0real + 1.04real);
    assert(dg_cc(8) == dg_cc(7) + dg_hh(8) + 1.0real / 7.0real + 1.04real);
    assert(dg_cc(9) == dg_cc(8) + dg_hh(9) + 1.0real / 8.0real + 1.04real);
    assert(dg_cc(10) == dg_cc(9) + dg_hh(10) + 1.0real / 9.0real + 1.04real);
    assert(dg_cc(11) == dg_cc(10) + dg_hh(11) + 1.0real / 10.0real + 1.04real);
    assert(dg_cc(12) == dg_cc(11) + dg_hh(12) + 1.0real / 11.0real + 1.04real);
}

/// bound (in units of U) on the error of the accumulated sum after n steps
spec fn dg_ee(y: real, n: nat) -> real {
    if n == 0 { 0.0real } else { ((n + 1) as real) * (1.0real / y) + dg_cc(n) }
}

spec fn dg_state(y: real, n: nat, z: f64, res: f64) -> bool {
    &&& fin(z) && fin(res) && n <= 12 && 0.0000001real <= y
    &&& (n as real) <= fval(z) <= 13.0real && 0.0real < fval(z)
    &&& n > 0 ==> y + (n as real) <= 13.01real
    &&& rabs(fval(z) - (y + (n as real))) <= dg_dd(y, n) * U()
    &&& rabs(-fval(res) - vdg_recips(y, n)) <= dg_ee(y, n) * U()
}

proof fn dg_step_z(y: real, n: nat, z: f64, res: f64)
    requires dg_state(y, n, z, res), fval(z) < 12.0real,
    ensures n < 12, fin(fadd(z, 1.0f64)), ((n + 1) as real) <= fval(fadd(z, 1.0f64)) <= 13.0real, y + ((n + 1) as real) <= 13.01real,
        rabs(fval(fadd(z, 1.0f64)) - (y + ((n + 1) as real))) <= dg_dd(y, n + 1) * U(),
{
    dg_lits(); dg_consts();
    dg_dd_bounds(y, n);
    let u = U();
    let d = dg_dd(y, n);
    assert(0.0real <= d * u <= 0.01real) by (nonlinear_arith) requires 0.0real <= d <= 91.0real, 0.0real < u <= 0.000000000000001real;
    let z1 = fval(z) + 1.0real;
    dg_add(z, 1.0f64);
    lemma_rnd_int(13); lemma_rnd_mono(z1, 13.0real);
    lemma_rnd_int(n as int + 1); lemma_rnd_mono((n as int + 1) as real, z1);
    let c = y + ((n + 1) as real) + 0.01real;
    assert(u * z1 <= u * c) by (nonlinear_arith) requires z1 <= c, u > 0.0real;
    assert(d * u + u * c == (d + c) * u) by (nonlinear_arith);
    assert(dg_dd(y, n + 1) == d + c);
}

proof fn dg_step_res(y: real, n: nat, z: f64, res: f64)
    requires dg_state(y, n, z, res), fval(z) < 12.0real,
    ensures fin(fdiv(1.0f64, z)), fin(fsub(res, fdiv(1.0f64, z))),
        rabs(-fval(fsub(res, fdiv(1.0f64, z))) - vdg_recips(y, n + 1)) <= dg_ee(y, n + 1) * U(),
{
    dg_lits(); dg_consts();
    dg_step_z(y, n, z, res);
    dg_dd_bounds(y, n); dg_cc_bounds(n); dg_recips_bounds(y, n); dg_recips_bounds(y, n + 1);
    let u = U();
    let zv = fval(z);
    let w = y + (n as real);
    let p = 1.0real / y;
    let d = dg_dd(y, n);
    dg_inv_pos(y, 0.0000001real);
    assert(1.0real / 0.0000001real == 10000000.0real);
    // 1/z against 1/(y+n), and its size
    let g = if n == 0 { p } else { 1.0real / (n as real) };
    let k = if n == 0 { 0.0real } else { 1.02real };
    if n == 0 {
        assert(d * u == 0.0real) by (nonlinear_arith) requires d == 0.0real;
        assert(zv == y);
        assert(1.0real / zv <= g);
        assert(rabs(1.0real / zv - 1.0real / w) <= k * u);
    } else {
        let r = n as real;
        dg_inv_pos(zv, r);
        assert(0.0real < 1.0real / r <= 1.0real) by (nonlinear_arith) requires r >= 1.0real;
        let c = 1.02real * u;
        let rw = r * w;
        let zw = zv * w;
        assert(rw <= zw) by (nonlinear_arith) requires rw == r * w, zw == zv * w, r <= zv, w > 0.0real;
        assert(d * u <= (1.02real * rw) * u) by (nonlinear_arith) requires d <= 1.02real * rw, u > 0.0real;
        assert((1.02real * rw) * u <= c * zw) by (nonlinear_arith) requires c == 1.02real * u, rw <= zw, u > 0.0real;
        dg_inv_diff(zv, w, d * u, c);
    }
    dg_inv_pos(zv, zv);
    assert(1.0real / zv >= 0.01real) by (nonlinear_arith) requires 0.0real < zv < 12.0real;
    assert(u * u <= 0.001real) by (nonlinear_arith) requires 0.0real < u <= 0.000000000000001real;
    dg_div(1.0f64, z);
    let q = fval(fdiv(1.0f64, z));
    let iz = 1.0real / zv;
    assert(u * iz <= u * g) by (nonlinear_arith) requires iz <= g, u > 0.0real;
    dg_umul(iz);
    // the new sum
    let s = vdg_recips(y, n);
    let s1 = vdg_recips(y, n + 1);
    assert(s1 == s + 1.0real / w);
    let np = ((n + 1) as real) * p;
    let e = dg_ee(y, n);
    assert(1.0real * p == p);
    assert(np <= 12.0real * p && np >= 0.0real) by (nonlinear_arith) requires np == ((n + 1) as real) * p, n < 12, p > 0.0real;
    assert(0.0real <= e * u <= 0.001real) by (nonlinear_arith) requires 0.0real <= e <= 1000000000.0real, 0.0real < u <= 0.000000000000001real;
    assert(u * g <= 0.001real) by (nonlinear_arith) requires 0.0real <= g <= 10000000.0real, 0.0real < u <= 0.000000000000001real;
    let rv = fval(res);
    let m = rabs(rv - q);
    assert(rabs(q - iz) <= u * iz);
    assert(rabs(-rv - s) <= e * u);
    assert(rabs(iz - 1.0real / w) <= k * u);
    assert(m <= s1 + 0.01real);
    dg_sub(res, fdiv(1.0f64, z));
    let m1 = p + dg_hh(n + 1) + 0.01real;
    assert(u * m <= u * m1) by (nonlinear_arith) requires m <= m1, u > 0.0real;
    let e1 = ((n + 2) as real) * p + dg_cc(n + 1);
    assert(((n + 2) as real) * p == np + p) by (nonlinear_arith) requires np == ((n + 1) as real) * p;
    assert(e1 == dg_ee(y, n + 1));
    assert(dg_cc(1) == 0.02real && dg_hh(1) == 0.0real);
    assert(e + g + k + m1 <= e1);
    assert(e * u + u * g + k * u + u * m1 <= e1 * u) by (nonlinear_arith) requires e + g + k + m1 <= e1, u > 0.0real;
}

proof fn dg_step(y: real, n: nat, z: f64, res: f64)
    requires dg_state(y, n, z, res), fval(z) < 12.0real,
    ensures dg_state(y, n + 1, fadd(z, 1.0f64), fsub(res, fdiv(1.0f64, z))), n < 12, fin(fdiv(1.0f64, z)),
{
    dg_step_z(y, n, z, res); dg_step_res(y, n, z, res);
}

/// loop invariant of the original
#[verifier::opaque]
spec fn dg_loop_inv(y: f64, n: nat, z: f64, res: f64) -> bool {
    if cmp_le(12.0f64, y) { n == 0 && z == y && res == 0.0f64 } else { fin(y) && fval(y) < 12.0real && dg_state(fval(y), n, z, res) }
}

proof fn dg_loop_start(y: f64)
    requires cmp_lt(0.000001f64, y),
    ensures dg_loop_inv(y, 0, y, 0.0f64),
{
    reveal(dg_loop_inv);
    dg_lits(); dg_consts();
    if !cmp_le(12.0f64, y) {
        let yv = fval(y);
        dg_inv_pos(yv, 0.0000001real);
        assert(0.0real * U() == 0.0real);
    }
}

proof fn dg_loop_step(y: f64, n: nat, z: f64, res: f64)
    requires dg_loop_inv(y, n, z, res), cmp_lt(z, 12.0f64),
    ensures dg_loop_inv(y, n + 1, fadd(z, 1.0f64), fsub(res, fdiv(1.0f64, z))), n < 12,
        fin(fdiv(1.0f64, z)), fin(fadd(z, 1.0f64)), fin(fsub(res, fdiv(1.0f64, z))),
{
    reveal(dg_loop_inv);
    dg_lits();
    dg_step(fval(y), n, z, res);
}

proof fn dg_loop_end(y: f64, n: nat, z: f64, res: f64)
    requires dg_loop_inv(y, n, z, res), !cmp_lt(z, 12.0f64),
    ensures cmp_le(12.0f64, z), dg_main(y, z, vdg_finish(res, z)),
{
    reveal(dg_loop_inv);
    dg_lits(); dg_consts(); dg_canon_ln(z); lemma_rnd_repr(0.5f64);
    let f = vdg_finish(res, z);
    let r = fdiv(1.0f64, z);
    let i = if isinf(z) { 0.0real } else if cmp_le(12.0f64, y) { 1.0real / fval(y) } else { 1.0real / (fval(y) + (n as real)) };
    let (s, e) = if cmp_le(12.0f64, y) { (0.0real, 0.0real) } else { (vdg_recips(fval(y), n), 13.0real * (1.0real / fval(y)) + 40.0real) };
    if cmp_le(12.0f64, y) {
        dg_high_recip(y);
        assert(rabs(-fval(res) - s) <= e * U()) by { assert(0.0real * U() == 0.0real); }
    } else {
        let yv = fval(y);
        let p = 1.0real / yv;
        dg_dd_bounds(yv, n); dg_cc_bounds(n); dg_recips_bounds(yv, n); dg_inv_pos(yv, 0.0000001real);
        let d = dg_dd(yv, n);
        assert(d * U() <= 95.0real * U()) by (nonlinear_arith) requires d <= 91.0real, U() > 0.0real;
        dg_recip_tail(z, yv + (n as real));
        let e0 = dg_ee(yv, n);
        assert(((n + 1) as real) * p <= 13.0real * p) by (nonlinear_arith) requires n <= 12, p > 0.0real;
        assert(e0 * U() <= e * U()) by (nonlinear_arith) requires e0 <= e, U() > 0.0real;
    }
    if fin(fln(z)) { dg_finish_err(res, z, i, s, e); } else {
        assert(ap(0.5f64, 0.5real, 0.5real, 0.0real));
        ap_mul(0.5f64, r, 0.5real, i, 0.5real, 0.091real, 0.0real, 1.0real, 0.0455real, 0.6real);
        dg_corr_f_err(r, i);
        dg_nonfin(fln(z), fmul(0.5f64, r), res, dg_corr_f(r));
    }
    if cmp_le(12.0f64, y) { dg_high(y, f); } else { dg_low(y, n, z, f, s, e); }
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

/// x < 0: witnesses for 1 - x are also witnesses for x
proof fn dg_reflected(x: f64)
    requires cmp_lt(x, 0.0f64), !vdg_special(x),
    ensures
        vdg_arg(x) == fsub(1.0f64, x),
        forall|s: f64| #[trigger] vdg_result(fsub(1.0f64, x), s) == s && vdg_result(x, s) == fadd(s, vdg_reflect(x)),
        forall|a: f64| #[trigger] canon(a) == fsub(1.0f64, x) ==> a == fsub(1.0f64, x),
{
    dg_flip_arg(x); lemma_cnan();
}

/// PI / (-PI * x).tan(), as the code computes it, is vdg_reflect(x)
proof fn dg_reflect_eq(x: f64)
    ensures forall|np: f64, m: f64, t: f64, q: f64| canon(np) == fneg(vdg_pi()) && canon(m) == fmul(np, x) && canon(t) == #[trigger] ftan(m)
        && canon(q) == fdiv(vdg_pi(), t) ==> #[trigger] canon(q) == canon(vdg_reflect(x)) || #[trigger] fmul(np, x) != fmul(np, x) || #[trigger] fdiv(vdg_pi(), t) != fdiv(vdg_pi(), t),
{
    lemma_cnan();
}

/// the original after its loop: the witnesses are z and the result
proof fn dg_loop_done(x: f64, n: nat, z: f64, res: f64)
    requires dg_loop_inv(x, n, z, res), !cmp_lt(z, 12.0f64), !vdg_special(x), !cmp_lt(x, 0.0f64),
    ensures cmp_le(12.0f64, z), dg_main(x, z, vdg_finish(res, z)), vdg_arg(x) == x,
        vdg_result(x, vdg_finish(res, z)) == vdg_finish(res, z),
{
    dg_loop_end(x, n, z, res);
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
