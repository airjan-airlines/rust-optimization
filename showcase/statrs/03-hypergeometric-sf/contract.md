# Frozen contract: Hypergeometric::sf

Source: independent bound agent (cc/opus). Frozen before the prover started; the prover could not change it.

## `Hypergeometric::sf` — variant `exact`

```rust
requires vopt_field_Hypergeometric_successes(*self) <= vopt_field_Hypergeometric_population(*self)
requires vopt_field_Hypergeometric_draws(*self) <= vopt_field_Hypergeometric_population(*self)
requires vopt_field_Hypergeometric_draws(*self) + vopt_field_Hypergeometric_successes(*self) <= u64::MAX
ensures  same(r, hyp_sf_exact(vopt_field_Hypergeometric_population(*self) as int, vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int, x as int))
```

## `Hypergeometric::sf` — variant `bound`

```rust
requires vopt_field_Hypergeometric_successes(*self) <= vopt_field_Hypergeometric_population(*self)
requires vopt_field_Hypergeometric_draws(*self) <= vopt_field_Hypergeometric_population(*self)
requires vopt_field_Hypergeometric_draws(*self) + vopt_field_Hypergeometric_successes(*self) <= u64::MAX
ensures  exists|v: f64| (if hyp_sf_summable(vopt_field_Hypergeometric_population(*self) as int, vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int, x as int, hyp_sf_max(vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int)) { fin(v) && rabs(fval(v) - hyp_sf_rsum(vopt_field_Hypergeometric_population(*self) as int, vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int, x as int, hyp_sf_max(vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int))) <= ((hyp_sf_max(vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int) - x) as real) * U() * hyp_sf_rabs_sum(vopt_field_Hypergeometric_population(*self) as int, vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int, x as int, hyp_sf_max(vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int)) } else { same(v, hyp_sf_exact(vopt_field_Hypergeometric_population(*self) as int, vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int, x as int)) }) && same(r, v)
```

## Spec helpers (what the contract's names mean)

```rust
pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;
pub open spec fn hyp_sf_lnf(x: int) -> f64 { canon(vopt_box_ln_factorial(x as u64)) }
pub open spec fn hyp_sf_lnbin(n: int, k: int) -> f64 { fsub(fsub(hyp_sf_lnf(n), hyp_sf_lnf(k)), hyp_sf_lnf(n - k)) }
pub open spec fn hyp_sf_min(n: int, s: int, d: int) -> int { if d + s >= n { d + s - n } else { 0 } }
pub open spec fn hyp_sf_max(s: int, d: int) -> int { if s <= d { s } else { d } }
pub open spec fn hyp_sf_term(n: int, s: int, d: int, i: int) -> f64 {
    fexp(fsub(fadd(hyp_sf_lnbin(s, i), hyp_sf_lnbin(n - s, d - i)), hyp_sf_lnbin(n, d)))
}
pub open spec fn hyp_sf_sum(n: int, s: int, d: int, x: int, hi: int) -> f64
    decreases hi - x
{
    if hi <= x { 0.0f64 } else { fadd(hyp_sf_sum(n, s, d, x, hi - 1), hyp_sf_term(n, s, d, hi)) }
}
pub open spec fn hyp_sf_exact(n: int, s: int, d: int, x: int) -> f64 {
    if x < hyp_sf_min(n, s, d) { 1.0f64 }
    else if x >= hyp_sf_max(s, d) { 0.0f64 }
    else { hyp_sf_sum(n, s, d, x, hyp_sf_max(s, d)) }
}
pub open spec fn hyp_sf_rsum(n: int, s: int, d: int, x: int, hi: int) -> real
    decreases hi - x
{
    if hi <= x { 0 as real } else { hyp_sf_rsum(n, s, d, x, hi - 1) + fval(hyp_sf_term(n, s, d, hi)) }
}
pub open spec fn hyp_sf_rabs_sum(n: int, s: int, d: int, x: int, hi: int) -> real
    decreases hi - x
{
    if hi <= x { 0 as real } else { hyp_sf_rabs_sum(n, s, d, x, hi - 1) + rabs(fval(hyp_sf_term(n, s, d, hi))) }
}
pub open spec fn hyp_sf_summable(n: int, s: int, d: int, x: int, hi: int) -> bool {
    hyp_sf_min(n, s, d) <= x < hi
        && (forall|i: int| x < i <= hi ==> fin(#[trigger] hyp_sf_term(n, s, d, i)))
        && hyp_sf_rabs_sum(n, s, d, x, hi) <= MAXF() / (4096 as real)
}

/// private fields of `Hypergeometric`, readable in its public contracts (added by vopt)
pub closed spec fn vopt_field_Hypergeometric_draws(x: Hypergeometric) -> u64 { x.draws }
pub closed spec fn vopt_field_Hypergeometric_population(x: Hypergeometric) -> u64 { x.population }
pub closed spec fn vopt_field_Hypergeometric_successes(x: Hypergeometric) -> u64 { x.successes }
```

## The bound agent's rationale

[sf] Domain: only the constructor's invariant (successes <= population, draws <= population) plus draws + successes not overflowing u64, which the original's min() needs (it panics in debug builds and gives a wrong minimum in release builds otherwise); every x is allowed. ln_factorial is kept as a deterministic black box, so repeated values can be cached or hoisted, but each summand keeps its exact bits: exp and ln have no known accuracy in the model, so no error against the true hypergeometric probability can be stated and no rewrite of the exponent is allowed. The ln_binomial k > n case (-inf) is omitted because it cannot occur for min <= x < i <= max. Exact variant: 1.0 below the minimum, 0.0 at or above the maximum, otherwise the left-to-right sum from 0.0 over i = x+1..=max. Bound variant: the same exact end cases; in between, the result is finite and within m*U*sum|t_i| of the exact real sum of the same m = max - x float terms, i.e. relative error m*2^-53 because the terms are exponentials. The original meets it: with e the error so far and T the absolute sum so far, a step's rounding error is at most min(|t|, U*|s+t|), which gives m*U*sum|t_i| for every m by induction with no second-order term (one U of room, since 0.0 + t_1 is exact). That induction is a hand argument; the helpers and clauses were only type-checked with Verus. It permits reordering and several accumulators. The witness is v = r (mention fin(r) to trigger the exists). If some term is not finite or the absolute sum exceeds MAXF/4096 (it should be about 1 at most, but exp is opaque so this cannot be proved; 4096 covers partial-sum growth for any u64 term count), the bound variant falls back to the original's bits (v is simply the returned value) instead of adding a precondition on callers.
