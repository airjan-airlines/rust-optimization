# Frozen contract: Binomial::entropy

Source: independent bound agent (cc/opus). Frozen before the prover started; the prover could not change it.

## `Binomial::entropy` — variant `exact`

```rust
requires vopt_field_Binomial_n(*self) < u64::MAX || binent_degenerate(vopt_field_Binomial_p(*self))
ensures  exists|s: f64| #[trigger] binent_wit(s) && same(s, if binent_degenerate(vopt_field_Binomial_p(*self)) { 0.0f64 } else { binent_fold(vopt_field_Binomial_p(*self), vopt_field_Binomial_n(*self), (vopt_field_Binomial_n(*self) + 1) as nat) }) && r == Some(s)
```

## `Binomial::entropy` — variant `bound`

```rust
requires vopt_field_Binomial_n(*self) < u64::MAX || binent_degenerate(vopt_field_Binomial_p(*self))
ensures  exists|s: f64| #[trigger] binent_wit(s) && (if binent_degenerate(vopt_field_Binomial_p(*self)) { same(s, 0.0f64) } else { if binent_regular(vopt_field_Binomial_p(*self), vopt_field_Binomial_n(*self)) { fin(s) && rabs(fval(s) - (-binent_sum(vopt_field_Binomial_p(*self), vopt_field_Binomial_n(*self), (vopt_field_Binomial_n(*self) + 1) as nat))) <= binent_err(vopt_field_Binomial_p(*self), vopt_field_Binomial_n(*self)) } else { same(s, binent_fold(vopt_field_Binomial_p(*self), vopt_field_Binomial_n(*self), (vopt_field_Binomial_n(*self) + 1) as nat)) } }) && r == Some(s)
```

## Spec helpers (what the contract's names mean)

```rust
/// always true; only the trigger of the `exists` in the contracts: assert(binent_wit(v)) names the witness v
pub open spec fn binent_wit(s: f64) -> bool { true }

/// p is exactly 0 or 1 (or -0.0): the distribution is a point mass and the entropy is 0.
pub open spec fn binent_degenerate(p: f64) -> bool { cmp_eq(p, 0.0f64) || cmp_eq(p, 1.0f64) }

/// value of the black box ln_factorial(x)
pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;
pub open spec fn binent_lnfact(x: u64) -> f64 { canon(vopt_box_ln_factorial(x)) }

/// the float pmf(k) for 0 < p < 1, k <= n: exp((ln_binomial(n, k) + k * ln p) + (n - k) * ln(1 - p))
pub open spec fn binent_pmf(p: f64, n: u64, k: int) -> f64 {
    fexp(fadd(
        fadd(
            fsub(fsub(binent_lnfact(n), binent_lnfact(k as u64)), binent_lnfact((n - k) as u64)),
            fmul(ffrom_int(k), fln(p))),
        fmul(ffrom_int(n - k), fln(fsub(1.0f64, p)))))
}

/// the original's accumulator after the terms 0..m, bit for bit
pub open spec fn binent_fold(p: f64, n: u64, m: nat) -> f64
    decreases m
{
    if m == 0 { 0.0f64 } else {
        let acc = binent_fold(p, n, (m - 1) as nat);
        let q = binent_pmf(p, n, m - 1);
        if cmp_eq(q, 0.0f64) { acc } else { fsub(acc, fmul(q, fln(q))) }
    }
}

/// exact real product q * ln(q) of the float values q = pmf(k) and ln(q); zero when q is zero
pub open spec fn binent_term(p: f64, n: u64, k: int) -> real {
    let q = binent_pmf(p, n, k);
    if cmp_eq(q, 0.0f64) { 0 as real } else { fval(q) * fval(fln(q)) }
}
/// exact sum of the terms 0..m
pub open spec fn binent_sum(p: f64, n: u64, m: nat) -> real
    decreases m
{ if m == 0 { 0 as real } else { binent_sum(p, n, (m - 1) as nat) + binent_term(p, n, m - 1) } }
/// exact sum of the magnitudes of the terms 0..m
pub open spec fn binent_abs(p: f64, n: u64, m: nat) -> real
    decreases m
{ if m == 0 { 0 as real } else { binent_abs(p, n, (m - 1) as nat) + rabs(binent_term(p, n, m - 1)) } }

/// term k is skipped (pmf is zero), or pmf(k) and its ln are finite and of sane size
/// (true ranges: pmf about [0, 1], ln about [-746, 710])
pub open spec fn binent_term_ok(p: f64, n: u64, k: int) -> bool {
    let q = binent_pmf(p, n, k);
    cmp_eq(q, 0.0f64) || (fin(q) && fin(fln(q))
        && rabs(fval(q)) <= (1000000 as real) && rabs(fval(fln(q))) <= (1000000 as real))
}
/// at most 2^50 trials and every term ok: a relative error analysis applies
pub open spec fn binent_regular(p: f64, n: u64) -> bool {
    n <= 1125899906842624 && forall|k: int| 0 <= k <= n ==> #[trigger] binent_term_ok(p, n, k)
}
/// 2 (n+2) U sum|q ln q|, plus 2 (n+2) ETA for products that underflow
pub open spec fn binent_err(p: f64, n: u64) -> real {
    (2 as real) * ((n + 2) as real) * (U() * binent_abs(p, n, (n + 1) as nat) + ETA())
}

/// private fields of `Binomial`, readable in its public contracts (added by vopt)
pub closed spec fn vopt_field_Binomial_n(x: Binomial) -> u64 { x.n }
pub closed spec fn vopt_field_Binomial_p(x: Binomial) -> f64 { x.p }
```

## The bound agent's rationale

[entropy] Domain: every Binomial that Binomial::new can build, except n == u64::MAX with 0 < p < 1, where the original's `self.n + 1` overflows; p in [0, 1] is not needed as an assumption. The result is always Some. pmf(k), exp and ln values have no known accuracy in the model, so both contracts keep every float pmf(k) and its ln exactly as the original computes them (ln_factorial is a pure u64 -> f64 black box; ln_binomial is only its two subtractions) and speak only about how the terms are combined. Exact: the bits of the original left-to-right fold from 0.0, skipping pmf == 0, and +0.0 for p == 0 or 1. Bound: the point-mass case stays exactly +0.0 (tests compare it exactly); otherwise the result is finite and within 2(n+2)U*sum|q ln q| + 2(n+2)ETA of the exact real -sum q*ln(q) over those float values. Standard analysis gives about (n+1)U*sum|q ln q| (one product plus at most n additions per term), so this leaves a factor of about 2; ETA covers products that underflow. The terms are essentially all of one sign, so this is a relative error of about 2(n+2)U, e.g. 2e-13 for n = 1000. It allows reordering, several accumulators and FMA in the sum, not a change of the pmf values. The model does not say that exp/ln return finite values, so rather than assume that of callers the bound applies when n <= 2^50 and all nonzero pmf values and their logs are finite with magnitude <= 1e6 (far beyond the real ranges); otherwise the original bits are required. Checked in the scratch copy with Verus: the exact contract implies the bound contract, so an original that meets the first meets the second; the executable code itself was not verified against the exact contract. binent_wit is always true and restricts nothing: it is only the trigger of the exists, so assert(binent_wit(v)) for the returned value v.
