# Prover agent's own report: Binomial::entropy

Written by the agent itself; the checks in README.md are what make it trustworthy.

DONE: `Binomial::entropy` is proved bit-exact against the frozen `exact` contract in both copies. The check measured x1.89 with --full (about 22.9 us -> 12.1 us per call); two other runs of the check gave x1.91 (same algorithm, before a ghost-only cleanup) and x1.75.

What changed (all in src/distribution/binomial/mod.rs; only `entropy` is observable):
- `entropy` now calls a private `entropy_sum::<N>` instead of folding over `pmf`. ln(p), ln(1-p) and ln_factorial(n) are computed once, and the per-term p == 0 / p == 1 / x > n checks are gone.
- ln_factorial(x) and ln_factorial(n-x) are read from a table of the first N values (N = 32, 171, 1024 or 4096, chosen from n). Values past the table are recomputed. The order of float operations is unchanged.

Difference from phase 1: its table was a heap `vec!` with `std` and a smaller stack array without, chosen by `cfg`, which is banned in `verus!`. The table is now always on the stack, so there is one proved code path.
- Stack use: n >= 1024 needs a table of about 32 KiB. This could matter on small no_std targets, where phase 1 used 8 KiB and the original used no table.
- For n >= 4096 the table covers only part of the range, so the gain shrinks as n grows. Speed there was not measured separately (the benchmark uses n < 4000).

Proof assumptions:
- Precondition (frozen): n < u64::MAX, or p is 0 or 1. Otherwise the original's `n + 1` overflows. Callers are not checked.
- `ln_factorial` is a deterministic black box, unchanged; exp and ln are black boxes of the float model.

Checks: all lift stages and all opt --full stages pass (266 verified, 0 errors; outputs equal on the harness inputs). Crate lib tests: 786 passed, 1 failed; the failure is the harness's own `vopt_dump`, which needs the VOPT_DUMP variable that I did not set. The 9 binomial doc tests pass, and the --no-default-features build compiles (its tests were not run). Tests under tests/ were not run by hand.
