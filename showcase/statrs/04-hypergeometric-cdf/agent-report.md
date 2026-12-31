# Prover agent's own report: Hypergeometric::cdf

Written by the agent itself; the checks in README.md are what make it trustworthy.

DONE: `Hypergeometric::cdf` is about 1.96x faster (check: 1.96, 1.96, 1.97; full run 1917 ns -> 970 ns, x1.976) and proved bit-exact against the frozen contract in both copies.

What changed (all in src/distribution/hypergeometric.rs of the CANDIDATE):
- `ln_factorial(successes)` and `ln_factorial(population - successes)` are computed once instead of once per term (this step alone: x1.52).
- The four remaining log-factorials per term (i, K-i, n-i, N-K-n+i) go through a small direct-mapped stack cache, because their arguments walk overlapping ranges of consecutive integers. The cache has 16 slots for x < 32 and 512 slots (8 KB of stack) otherwise.
- New private items: `Hypergeometric::sum_terms` and `LnFactorialCache`. No public API change. The terms are still added in the original order.

Speedup by workload (separate side benchmark, before -> after): Fisher-style tables 4.6-4.9 us -> 2.1-2.3 us; gene-set sizes ~700 -> ~480 ns; acceptance sampling 310 -> 234 ns.

Not done:
- The phase 1 draft (pmf ratio recurrence) was dropped: it is not bit-exact, so it cannot meet the frozen contract.
- Zero terms below min() are not skipped: `exp` and `ln_factorial` are black boxes, so skipping them cannot be proved.
- `sf()` is unchanged.

Verification: lift and opt checks pass with --full (original 261 verified, candidate 266 verified, 0 errors). The crate's 785 unit tests and 5 hypergeometric doc tests pass. A deliberately broken cache was rejected by Verus.

For review:
- The result is proved under the frozen precondition (successes <= population, draws <= population, draws + successes <= u64::MAX).
- `ln_factorial` is a trusted deterministic black box.
- The cache calls `ln_factorial(0)` with a constant argument, so the compiler may evaluate ln(1.0) at build time. The float model does not cover that case; the value is exactly 0 either way.
- The lift adds a crate-private glob re-export in src/distribution/mod.rs (both copies) so that `function::factorial` can name the spec fns.
- During the work I ran side benchmarks in the pipeline's shared `plain` target directory, which made cargo reuse my binary as the "original" for seven opt checks (they showed about x1.1). I forced rebuilds by touching the source files (contents unchanged) and re-ran every check; all check figures above except the x1.52 (measured before the mix-up) come from after the rebuild.
