# Frozen contract: Kolmogorov-Smirnov one-sample p-value

Source: independent bound agent (cc/opus). Frozen before the prover started; the prover could not change it.

## `onesample_birnbaum_tingey_onesided_pvalue` — variant `single`

```rust
requires fin(n)
requires (0 as real) <= fval(n)
requires ks_last(d, n) <= i32::MAX as int
ensures  same(r, fmul(d, ks_sum(d, n, (ks_last(d, n) + 1) as nat)))
```

## Spec helpers (what the contract's names mean)

```rust
pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;
/// value of `ln_factorial(x)`
pub open spec fn ks_lnf(x: int) -> f64 { canon(vopt_box_ln_factorial(x as u64)) }
/// value of `x as u64` (truncating, saturating, NaN -> 0)
pub open spec fn ks_to_u64(x: f64) -> int { choose|k: int| res_to_int(x, k, 0, u64::MAX as int) }
/// value of `x as i32` (truncating, saturating, NaN -> 0)
pub open spec fn ks_to_i32(x: f64) -> int { choose|k: int| res_to_int(x, k, i32::MIN as int, i32::MAX as int) }
/// value of `binomial(n, k)`
pub open spec fn ks_binomial(n: int, k: int) -> f64 {
    if k > n { 0.0f64 }
    else { ffloor(fadd(0.5f64, fexp(fsub(fsub(ks_lnf(n), ks_lnf(k)), ks_lnf(n - k))))) }
}
/// last index of the sum: `(n * (1.0 - d)).floor() as u64`
pub open spec fn ks_last(d: f64, n: f64) -> int { ks_to_u64(ffloor(fmul(n, fsub(1.0f64, d)))) }
/// term j of the Birnbaum-Tingey sum
pub open spec fn ks_term(d: f64, n: f64, j: int) -> f64 {
    fmul(
        fmul(ks_binomial(ks_to_u64(n), j), fpowi(fadd(fdiv(ffrom_int(j), n), d), (j - 1) as i32)),
        fpowi(fsub(fsub(1.0f64, d), fdiv(ffrom_int(j), n)), (ks_to_i32(n) - j) as i32))
}
/// terms 0..k added left to right, starting from 0.0
pub open spec fn ks_sum(d: f64, n: f64, k: nat) -> f64 decreases k {
    if k == 0 { 0.0f64 } else { fadd(ks_sum(d, n, (k - 1) as nat), ks_term(d, n, k - 1)) }
}
```

## The bound agent's rationale

[onesample_birnbaum_tingey_onesided_pvalue] Bit-exact, on every input for which the original's i32 exponent arithmetic does not overflow. Domain: n is a sample count (finite, non-negative), and the last summation index fits in i32; ks_onesample satisfies this for any CDF with values in [0,1] and fewer than 2^31 samples. The index bound is stated directly because floor is a black box in the model, so it cannot be derived from bounds on d and n. Nothing is required of d. Why not an error bound: the terms are products of black boxes (ln_factorial, exp, floor, powi), so a bound could only cover the final additions, and it would need every term finite and the sum not to overflow. Callers do reach inputs where that fails: d = 0 (0^-1 = inf, then 0*inf = NaN) and n above about 1000 (the binomial overflows to inf). ks_onesample returns or clamps those NaN/inf results, so a bound would either exclude reachable inputs or leave them unspecified. The additions are also a small part of the cost next to the powi and binomial calls, so exactness gives up little speed. The binomial is spelled out over ln_factorial as the black box, so its value is fully fixed while loop-invariant work such as ln_factorial(n), 1-d and the integer casts can still be hoisted or shared without changing a bit of the p-value.
