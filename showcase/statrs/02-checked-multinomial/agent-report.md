# Prover agent's own report: checked_multinomial

Written by the agent itself; the checks in README.md are what make it trustworthy.

DONE: `checked_multinomial` is x2.66 faster on the harness mix (159.5 -> 59.9 ns per call; an earlier run of the same code gave x2.72). It is proved bit-exact against the frozen `exact` contract.

What changed (CANDIDATE, src/function/factorial.rs only):
- With 8 or more counts, log-factorials go through a 16-slot direct-mapped stack cache in the new private fn `sum_and_ln_cached`. Repeated counts cost a lookup instead of ln/ln_gamma. The subtraction order is unchanged.
- With fewer than 8 counts, the original fold runs unchanged, so there is no cache setup.
- Counts above MAX_FACTORIAL (170) go through a small out-of-line private fn, `ln_factorial_large`. With the call inlined in the loop, each large count took about 17 ns instead of 10. The likely cause is register save/restore in ln_gamma making each call wait for the previous one.
- This replaces the phase 1 design (a table filled up front). That version was 1.6x slower than the original on 12 large counts and about 1.2x slower on 100 counts of 50/51.
- The cache is a new copy of the hypergeometric.rs design. LnFactorialCache was not moved to a shared place, and hypergeometric.rs is untouched.

Per-case timings (separate scratch benchmark, best of 3 runs, original -> candidate):
- 100 counts in 0..4: 399 -> 101 ns (x3.9)
- 100 counts of 50 or 51: 263 -> 95 ns (x2.8)
- 2 to 6 counts: no slowdown (x1.02 to x1.22)
- SLOWER, all-distinct counts up to 170: 8 counts 26.7 -> 29.8 ns, 16 counts 47.5 -> 52.7 ns, 40 counts 114 -> 131 ns (10-14% more time)
- SLOWER, 8 to 128 large counts (1000 and up, mostly distinct): 2-5% more time

Proof and checks:
- Both copies are proved, and all lift and opt stages pass. The only precondition is the frozen one: the counts sum to at most u64::MAX. `ln_factorial` is a deterministic black box, unchanged.
- In the ORIGINAL only specs, proofs, closure type annotations and verus! wrappers were added (including around `MAX_FACTORIAL`); the erasure check passes.
- The candidate's crate tests pass (787 unit, 193 in the other test target; 2 unit tests and 4 others are marked ignored).
