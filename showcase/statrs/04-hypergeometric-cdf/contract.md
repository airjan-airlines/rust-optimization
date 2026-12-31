# Frozen contract: Hypergeometric::cdf

Source: independent bound agent (cc/opus). Frozen before the prover started; the prover could not change it.

## `Hypergeometric::cdf` — variant `single`

```rust
requires vopt_hg_succ(*self) <= vopt_hg_pop(*self)
requires vopt_hg_draws(*self) <= vopt_hg_pop(*self)
requires vopt_hg_draws(*self) + vopt_hg_succ(*self) <= u64::MAX
ensures  same(r, vopt_hg_cdf(vopt_hg_pop(*self), vopt_hg_succ(*self), vopt_hg_draws(*self), x as int))
```

## Spec helpers (what the contract's names mean)

```rust
pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;

/// The distribution's parameters (private fields): population N, successes K, draws n.
pub closed spec fn vopt_hg_pop(d: Hypergeometric) -> int { d.population as int }
pub closed spec fn vopt_hg_succ(d: Hypergeometric) -> int { d.successes as int }
pub closed spec fn vopt_hg_draws(d: Hypergeometric) -> int { d.draws as int }

/// `f64::NEG_INFINITY`.
pub open spec fn vopt_hg_neg_inf() -> f64 { choose|f: f64| isinf(f) && neg(f) }

/// `ln(n!)` exactly as the crate's `ln_factorial` returns it.
pub open spec fn vopt_hg_ln_fact(n: int) -> f64 { canon(vopt_box_ln_factorial(n as u64)) }

/// `ln_binomial(n, k)`, bit for bit.
pub open spec fn vopt_hg_ln_binom(n: int, k: int) -> f64 {
    if k > n { vopt_hg_neg_inf() } else { fsub(fsub(vopt_hg_ln_fact(n), vopt_hg_ln_fact(k)), vopt_hg_ln_fact(n - k)) }
}

/// The i-th term of the CDF sum: exp(ln C(succ, i) + ln C(pop - succ, draws - i) - ln C(pop, draws)).
pub open spec fn vopt_hg_term(pop: int, succ: int, draws: int, i: int) -> f64 {
    fexp(fsub(fadd(vopt_hg_ln_binom(succ, i), vopt_hg_ln_binom(pop - succ, draws - i)), vopt_hg_ln_binom(pop, draws)))
}

/// Terms 0..m added left to right, starting from +0.0.
pub open spec fn vopt_hg_sum(pop: int, succ: int, draws: int, m: nat) -> f64
    decreases m
{
    if m == 0 { 0.0f64 } else { fadd(vopt_hg_sum(pop, succ, draws, (m - 1) as nat), vopt_hg_term(pop, succ, draws, m - 1)) }
}

/// The value of `cdf(x)`: 0 below the support, 1 from its maximum on, the sum of terms 0..=x between.
pub open spec fn vopt_hg_cdf(pop: int, succ: int, draws: int, x: int) -> f64 {
    if x < draws + succ - pop { 0.0f64 }
    else if x >= succ || x >= draws { 1.0f64 }
    else { vopt_hg_sum(pop, succ, draws, (x + 1) as nat) }
}
```

## The bound agent's rationale

[cdf, ziggurat] Hypergeometric::cdf: bit-exact. Domain: successes <= population and draws <= population are what Hypergeometric::new enforces; draws + successes <= u64::MAX is needed because min() adds them in u64 (the original panics or wraps beyond that). There is no precondition on x or on any float. Value: 0.0 below the support, 1.0 from its maximum on, otherwise the terms exp(ln_binomial + ln_binomial - ln_denom) for i = 0..=x added left to right from +0.0, with ln_factorial as a deterministic black box, so hoisting or reusing equal ln_factorial/ln_binomial values is allowed but reordering the sum is not. Why not an error bound: inverse_cdf brackets and bisects on cdf and fishers_exact returns it as a p-value; a left-to-right sum of non-negative terms is monotone in x even after rounding, and an n*U()*sum|t_i| bound would not guarantee that. exp and ln_factorial are black boxes, so a bound would also need finiteness assumptions on them that callers cannot check. Checked in the scratch copy: Verus proves this contract for the original logic with the fold written as the equivalent loop; the fold form itself was not proved. ziggurat: DELIBERATELY NO CONTRACT, although it returns f64 (this does not mean 'no float outputs' or 'any result is fine'). Its result and the final RNG state depend on the generic RNG and on FnMut closures; Verus rejects rng.random() (no spec, and assume_specification is banned), and a vopt_box_* would be false because the function is not pure (it would license reusing a sample). The contract callers need is: for the same starting RNG state, the same return value bit for bit and the same final RNG state (same draws, same types, same order), so seeded streams stay reproducible. That cannot be stated provably here, so ziggurat should keep its exact original code; a changed ziggurat should be rejected, not given a weaker contract by the prover.
