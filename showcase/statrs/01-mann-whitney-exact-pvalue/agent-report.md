# Prover agent's own report: Mann-Whitney U exact p-value

Written by the agent itself; the checks in README.md are what make it trustworthy.

DONE: In `calc_mwu_exact_pvalue`, replaced the enumeration of all C(n1+n2, k) rank combinations with a polynomial-time count. The region check reports x76.1 (49264 ns -> 647 ns per `mannwhitneyu` call), with ALL OPT STAGES OK (314 verified, 0 errors).

What changed (candidate, all in src/stats_tests/mannwhitneyu.rs):
- `mwu_threshold`: turns the float comparison `u <= U` into one integer threshold (NaN, infinite and fractional u included).
- `mwu_combinations`: computes C(m+k, k) by exact multiply/divide instead of counting.
- `mwu_count_below`: counts combinations by U value with an in-place DP (Gaussian binomial coefficients, two passes per rank), only over the shorter tail of the symmetric distribution.
- `mwu_fraction_below`: floating-point fallback for when the counts could overflow i64.

What is proved: original and candidate both meet the frozen bit-exact contract `same(r, mwu_pvalue(u, n1, n2))`, under its precondition (n1, n2 >= 1 and C(n1+n2, min(n1, n2)) <= i32::MAX). `mannwhitneyu` does not enforce that last bound.

Not covered by the proof:
- Beyond the i32 bound the original overflows its counters (panic in debug, wrong p-value in release), so results there can differ on purpose.
- `mwu_fraction_below` is unreachable under the precondition. Verus proves only that it has no overflow or out-of-bounds access, not its values. In a throwaway test it matched the exact integer counts to about 6e-16 relative error, for sizes up to 28 vs 30.

Tests: in a scratch copy of the candidate, the crate's lib tests (786) and the other test binary with non-ignored tests (193) passed, with the vopt harness tests skipped.

Existing bug, kept on purpose because the contract is bit-exact: when n1 <= n2 the original returns the complement of the p-value. Example: x=[10,11], y=[1,2,3], Exact, Greater gives 0.9, but the correct value is 0.1 (the asymptotic method gives 0.074). With the larger sample as x, [10,11,12] vs [1,2], it correctly gives 0.1. The cause is the `if k == n1 { 1.0 - ... }` branch; this is worth reporting upstream.
