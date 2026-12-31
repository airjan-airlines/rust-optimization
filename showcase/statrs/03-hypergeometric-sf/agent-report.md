# Prover agent's own report: Hypergeometric::sf

Written by the agent itself; the checks in README.md are what make it trustworthy.

DONE: `Hypergeometric::sf` is proved bit-exact (frozen contract, `exact` variant) at x2.21 (original 3990 ns, candidate 1804 ns per call in the last full check; five consecutive checks gave x2.21-2.22).

What changed (only `src/distribution/hypergeometric.rs`; no public API change):
- `sf` tabulates `ln_factorial` once in a stack array instead of making six calls per term. The four varying arguments run over ranges of consecutive integers, one of which is always `0..terms`; the table covers that range and any other range that continues it. Arguments outside the table are computed directly. `ln_factorial(successes)` and `ln_factorial(population - successes)` are hoisted. On the benchmark inputs this is about 223 calls per input instead of 485 (222 distinct arguments, by a separate count).
- Exponents are computed in blocks of 32 and then summed in a separate loop, in the original order. This keeps the running sum out of the loop that calls `ln_factorial`, which appears to have forced each call to wait for the previous one. `ln_factorial` is called through a small `#[inline(never)]` wrapper for the same reason.

The phase 1 draft was replaced. It used a ratio recurrence with no factorials, and neither contract variant can be proved for it: both define the result through the black boxes `exp` and `ln_factorial`, which the draft does not evaluate on those values. The x2.21 is for this new version, not the draft.

Checks: all lift and opt stages OK (original 262 verified, candidate 272 verified, 0 errors), outputs equal on the harness inputs, and the crate's unit, integration and doc tests pass. The harness's `vopt_dump` test fails under a plain `cargo test` because it needs the `VOPT_DUMP` variable.

Notes for review:
- The proof holds under the frozen precondition: successes <= population, draws <= population, and draws + successes fits in u64. The constructor does not enforce the last one; callers were not checked.
- `ln_factorial` is a deterministic black box, and `cdf` is marked `external_body` in both copies (its code is unchanged and not verified here).
- During the work I built experiments in the original's shared cargo target directory, `.crate-target/statrs-stacked/plain`. That left a stale binary, so three intermediate checks showed a wrong x1.29-1.33. I touched the sources to force a rebuild and reran the lift and opt checks; all figures above are from after that. The final opt checks rebuilt from the correct sources, but any other run sharing that directory should confirm it rebuilds.
- Timings vary by about 10-15% between processes, for both versions; the ratio stayed stable.
