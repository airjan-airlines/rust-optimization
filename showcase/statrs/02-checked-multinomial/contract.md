# Frozen contract: checked_multinomial

Source: independent bound agent (cc/opus). Frozen before the prover started; the prover could not change it.

## `checked_multinomial` — variant `exact`

```rust
requires cm_count(ni@) <= u64::MAX as int
ensures  exists|v: f64| same(v, ffloor(fadd(0.5f64, fexp(cm_log_seq(n, ni@))))) && r == (if cm_count(ni@) == n as int { Some(v) } else { None })
```

## `checked_multinomial` — variant `bound`

```rust
requires cm_count(ni@) <= u64::MAX as int
requires fin(cm_lnf(n))
requires forall|i: int| 0 <= i < ni@.len() ==> fin(cm_lnf(#[trigger] ni@[i]))
requires cm_abs_sum(n, ni@) <= MAXF() / (4096 as real)
ensures  exists|s: f64| rabs(fval(s) - cm_log_real(n, ni@)) <= ((ni@.len() + 2) as real) * U() * cm_abs_sum(n, ni@) && fin(s) && exists|v: f64| same(v, ffloor(fadd(0.5f64, fexp(s)))) && r == (if cm_count(ni@) == n as int { Some(v) } else { None })
```

## Spec helpers (what the contract's names mean)

```rust
pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;
pub open spec fn cm_lnf(x: u64) -> f64 { canon(vopt_box_ln_factorial(x)) }
pub open spec fn cm_count(s: Seq<u64>) -> int
    decreases s.len()
{ if s.len() == 0 { 0 } else { cm_count(s.drop_last()) + (s.last() as int) } }
pub open spec fn cm_log_seq(n: u64, s: Seq<u64>) -> f64
    decreases s.len()
{ if s.len() == 0 { cm_lnf(n) } else { fsub(cm_log_seq(n, s.drop_last()), cm_lnf(s.last())) } }
pub open spec fn cm_log_real(n: u64, s: Seq<u64>) -> real
    decreases s.len()
{ if s.len() == 0 { fval(cm_lnf(n)) } else { cm_log_real(n, s.drop_last()) - fval(cm_lnf(s.last())) } }
pub open spec fn cm_abs_sum(n: u64, s: Seq<u64>) -> real
    decreases s.len()
{ if s.len() == 0 { rabs(fval(cm_lnf(n))) } else { cm_abs_sum(n, s.drop_last()) + rabs(fval(cm_lnf(s.last()))) } }
```

## The bound agent's rationale

[checked_multinomial] Public API function returning None unless the counts add up to n, otherwise floor(0.5 + exp(ln n! - sum ln n_i!)). Domain: the only exact-variant precondition is that the integer sum of ni fits in u64 (otherwise the original panics in debug and wraps in release); a sum different from n stays in the domain and must give None. ln_factorial is a pure crate function and is treated as a deterministic black box. Exact: Some/None is pinned, and the value is the left-to-right subtraction followed by the unchanged exp, +0.5 and floor. Bound: exp and floor have no known accuracy, so no numeric bound on the returned value is possible; instead the log-coefficient s is bounded and the rest is pinned given s. The original does k = ni.len() rounded subtractions, with error at most k*U*(|ln n!| + sum |ln n_i!|) (no second-order term: each rounding error is also at most the magnitude of the subtracted term); the bound uses k+2, leaving room to recombine partial sums while keeping s as accurate as the original's error class. The bound variant NEEDS two more preconditions than the exact one, because nothing is known about a black box: the ln_factorial values used are finite and their absolute sum is at most MAXF/4096. By magnitude these hold for real inputs (ln(u64::MAX!) is about 8e20), and MAXF/4096 avoids any limit on the slice length. Both contracts were proved in Verus for a while-loop transcription of the original fold, with ln_factorial as an assumed black box. Under the bound, results whose exp is near a half-integer, or large coefficients, may differ from the original's bits; callers needing identical bits should use the exact variant.
