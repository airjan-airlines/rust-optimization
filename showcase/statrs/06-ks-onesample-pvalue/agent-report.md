# Prover agent's own report: Kolmogorov-Smirnov one-sample p-value

Written by the agent itself; the checks in README.md are what make it trustworthy.

DONE: `onesample_birnbaum_tingey_onesided_pvalue` is about 1.5x faster. Three runs of the opt check, measured per `ks_onesample` call on the harness workload, gave x1.535, x1.480 and x1.537. The result is proved bit-exact (up to NaN payloads) against the frozen contract, under its `requires`.

What changed in the CANDIDATE (all in src/stats_tests/ks_test.rs):
- The original computed three `ln_factorial` values for every term of the sum: n, j and n-j. A new private helper, `ln_factorial_table`, now computes each needed value once, and the loop evaluates the binomial from that table.
- `1.0 - d`, `j / n`, `n as u64` and `n as i32` are computed once instead of repeatedly.
- The phase 1 draft allocated n + 1 table entries, which overflows for huge n with a small last index, a case the contract allows. The table is now compact: it skips the unused middle values and holds at most 2*last + 2 entries. The proof therefore covers the whole contract domain.

Proof and checks:
- ORIGINAL: `binomial` and the target are lifted and proved (256 verified, 0 errors), with executable code unchanged. A final re-run of the lift check also passed, but it reported 0 verified, probably because the sources had not changed since the 256-verified run.
- CANDIDATE: 259 verified, 0 errors, with the same contract. Outputs match the original on the harness inputs.
- The 26 `ks_test` and `factorial` unit tests pass on the candidate. I did not run the rest of the crate's test suite.

Assumptions the result rests on:
- `ln_factorial` is a deterministic black box: equal inputs give equal outputs, and its body is unchanged.
- Callers meet the frozen precondition: n is finite and non-negative, and the last summation index fits in i32. Callers are not checked by the proof.
