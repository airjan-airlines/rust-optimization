// src/function/gamma.rs — changed functions, AFTER (plain Rust, as merged)
// ...
/// Computes the Digamma function which is defined as the derivative of
/// the log of the gamma function. The implementation is based on
/// "Algorithm AS 103", Jose Bernardo, Applied Statistics, Volume 25, Number 3
/// 1976, pages 315 - 317
pub fn digamma(x: f64) -> f64 {
    let d1 = -0.57721566490153286;
    let d2 = 1.6449340668482264365;
    let s = 1e-6;
    if x > s {
        return digamma_pos(x);
    }
    if x == f64::NEG_INFINITY || x.is_nan() {
        return f64::NAN;
    }
    if x <= 0.0 && x.floor() == x {
        return f64::NEG_INFINITY;
    }
    if x < 0.0 {
        return digamma_pos(1.0 - x) + f64_consts::PI / (-f64_consts::PI * x).tan();
    }
    d1 - 1.0 / x + d2 * x
}

fn digamma_pos(x: f64) -> f64 {
    if x >= 12.0 {
        return digamma_tail(x, 0.0);
    }
    let mut sum = 0.0;
    let mut z = x;
    if z < 4.0 {
        sum = recip_sum4(z);
        z = z + 1.0 + 1.0 + 2.0;
    } else {
    }
    if z < 8.0 {
        sum += recip_sum4(z);
        z += 4.0;
    } else {
    }
    if z < 12.0 {
        let k = if z < 10.0 { 2.0 } else { 0.0 };
        sum += k * (z + 0.5) / (z * (z + 1.0));
        z += k;
        let k = if z < 11.0 { 1.0 } else { 0.0 };
        sum += 1.0 / z + k / (z + 1.0);
        z += 1.0 + k;
    } else {
    }
    digamma_tail(z, sum)
}

#[inline(always)]
fn digamma_tail(z: f64, sum: f64) -> f64 {
    let s3 = 1.0 / 12.0;
    let s4 = 1.0 / 120.0;
    let s5 = 1.0 / 252.0;
    let s6 = 1.0 / 240.0;
    let s7 = 1.0 / 132.0;
    let i = 1.0 / z;
    let r = i * i;
    let p = (s3 - r * s4) + (r * r) * ((s5 - r * s6) + (r * r) * s7);
    ((z.ln() - 0.5 * i) - sum) - r * p
    }

#[inline(always)]
fn recip_sum4(z: f64) -> f64 {
    let a = z * (z + 3.0);
    let b = a + 2.0;
    (2.0 * z + 3.0) * (a + b) / (a * b)
}

pub fn inv_digamma(x: f64) -> f64 {
