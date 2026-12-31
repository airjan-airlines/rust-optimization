# Frozen contract: Mann-Whitney U exact p-value

Source: independent bound agent (cc/opus). Frozen before the prover started; the prover could not change it.

## `calc_mwu_exact_pvalue` — variant `single`

```rust
requires n1 >= 1
requires n2 >= 1
requires mwu_total(n1 as int, n2 as int) <= 0x7fff_ffff
ensures  same(r, mwu_pvalue(u, n1 as int, n2 as int))
```

## Spec helpers (what the contract's names mean)

```rust
/// The size of the smaller sample.
pub open spec fn mwu_k(n1: int, n2: int) -> int { if n1 <= n2 { n1 } else { n2 } }

/// Number of ways to choose k of m items (Pascal's rule).
pub open spec fn mwu_binom(m: nat, k: nat) -> nat
    decreases m
{
    if k == 0 { 1 }
    else if m == 0 { 0 }
    else { mwu_binom((m - 1) as nat, (k - 1) as nat) + mwu_binom((m - 1) as nat, k) }
}

/// Number of ways to choose k distinct indices from lo..n such that
/// u <= (base + sum of the chosen indices) as f64. Each step either takes index lo or skips it.
pub open spec fn mwu_hits(u: f64, lo: int, n: int, k: nat, base: int) -> nat
    decreases n - lo
{
    if k == 0 { if cmp_le(u, ffrom_int(base)) { 1 } else { 0 } }
    else if lo >= n { 0 }
    else { mwu_hits(u, lo + 1, n, (k - 1) as nat, base + lo) + mwu_hits(u, lo + 1, n, k, base) }
}

/// Among all assignments of ranks 1..=n1+n2 to the smaller sample (size k), the number whose
/// U statistic, (sum of 0-based indices) + k - k(k+1)/2, is at least u.
pub open spec fn mwu_count(u: f64, n1: int, n2: int) -> nat {
    let k = mwu_k(n1, n2);
    mwu_hits(u, 0, n1 + n2, k as nat, k - (k * (k + 1)) / 2)
}

/// The number of such assignments.
pub open spec fn mwu_total(n1: int, n2: int) -> nat {
    mwu_binom((n1 + n2) as nat, mwu_k(n1, n2) as nat)
}

/// The p-value as the original computes it: hits / total, complemented when x is the smaller
/// (or equally large) sample.
pub open spec fn mwu_pvalue(u: f64, n1: int, n2: int) -> f64 {
    let frac = fdiv(ffrom_int(mwu_count(u, n1, n2) as int), ffrom_int(mwu_total(n1, n2) as int));
    if n1 <= n2 { fsub(1.0f64, frac) } else { frac }
}
```

## The bound agent's rationale

[calc_mwu_exact_pvalue] Bit-exact. The function counts, over all C(n1+n2, k) rank assignments of the smaller sample (k = min(n1, n2)), how many have a U statistic >= u, then does one division (and one subtraction from 1 when n1 <= n2). The two counts are exact integers, so any faster way of counting (dynamic programming over the U distribution, symmetry, incremental sums) can reproduce every bit of the p-value; an error bound would only permit a slightly wrong p-value or a miscount and gives callers nothing. The count is specified by a take-or-skip recursion over the indices, independent of enumeration order, and the comparison is the IEEE `<=`, so u is unrestricted: fractional, infinite and NaN values are covered (NaN counts nothing). Domain: both samples are non-empty, which mannwhitneyu checks before calling; and the total number of combinations fits in i32, because the original's counters default to i32 and overflow beyond that (panic in debug, wrong p-value in release). That last clause is a real restriction on callers: mannwhitneyu does not enforce it, and Exact with e.g. 17 vs 17 samples, or Automatic with e.g. 8 vs 100, exceeds it.
