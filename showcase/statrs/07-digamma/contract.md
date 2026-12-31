# Frozen contract: digamma (error bound, not in thread)

Source: independent bound agent (cc/opus). Frozen before the prover started; the prover could not change it.

## `digamma` — variant `exact`

```rust
ensures  same(r, vdg(x))
```

## `digamma` — variant `bound`

```rust
ensures  exists|z: f64| (if vdg_special(x) || cmp_le(12.0f64, vdg_arg(x)) { same(z, vdg_arg(x)) } else { rabs(fval(z) - (25 as real) / (2 as real)) <= (1 as real) / (2 as real) && fin(z) }) && #[trigger] vdg_shifted(vdg_arg(x), z) && exists|s: f64| (if vdg_special(x) { same(s, vdg(x)) } else if fin(fln(z)) { rabs(fval(s) - vdg_real(vdg_arg(x), z)) <= vdg_err(vdg_arg(x), z) && fin(s) } else { same(s, fln(z)) }) && same(r, #[trigger] vdg_result(x, s))
```

## Spec helpers (what the contract's names mean)

```rust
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
```

## The bound agent's rationale

[digamma] Domain: no precondition in either variant, because callers (entropies, harmonic, inv_digamma) are outside Verus and pass any f64; NaN, -inf, the poles 0,-1,-2,..., +inf and overflow are all covered. Exact: same(r, vdg(x)) restates the original operation by operation (at most 12 recurrence steps, always enough for x > 0). Bound: ln and tan are black boxes, so the contract is stated around them. NaN, -inf, poles and 0 < x <= 1e-6 stay bit-exact. Otherwise let y = x, or fl(1-x) for x < 0. z is the argument given to ln: y itself if y >= 12, else a float in [12,13] equal to y + n for a whole n <= 12, up to 96U absolute. 96U covers the relative-error analysis of up to 12 rounded additions (about 90U), and either step count is allowed only where rounding makes y + n borderline; by the recurrence both are the same mathematical value. s = digamma(y) must be within 4U(|ln z| + 1) for y >= 12, or 4U(|ln z| + 4/y + 15) for y < 12, of the exact real value ln(z) - sum 1/(y+k) - series(y+n), with the library's ln(z). A hand first-order analysis of the original gives about U(2|ln z| + 0.3) and U(3|ln z| + 14/y + 46); in about 180,000 sampled points plus values near integers the original used at most 45% of the bound. These are numerical checks and a hand analysis, not a Verus proof. For y around 1 to 12 the bound is about 1e-14 or less, the order of the 1e-14 tolerance in the crate's tests, so those tests remain a separate check. This allows combining the reciprocals, FMA, and other polynomial evaluation orders, but not dropping series terms or using a less accurate method. If the black-box ln(z) is not finite, s must equal it, which the original also returns. For x < 0 the reflection s + PI/tan(-PI*x) is computed exactly as before from s, since no accuracy is known for tan near the poles.
