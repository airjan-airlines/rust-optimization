# Prover agent's own report: digamma (error bound, not in thread)

Written by the agent itself; the checks in README.md are what make it trustworthy.

DONE: `digamma` (src/function/gamma.rs) now adds the shift reciprocals in groups instead of one division per step. Proved against the frozen contract, variant `bound`, in both copies. The last region-check reported x1.232.

What changed (candidate):
- `digamma` calls a new private helper `digamma_pos` for x > 1e-6, and for 1 - x when x < 0. It no longer calls itself.
- `digamma_pos` shifts z to 12..=13 in strides of 4, 4, 2 or 0, and 2 or 1. Each stride of 4 uses one division: `recip_sum4` computes (2z+3)(a+b)/(ab) with a = z(z+3), b = a+2. The last strides pick constants instead of branching.
- `digamma_tail` keeps the same `ln` call and the same series terms, but evaluates the polynomial in Estrin order.
- NaN, -inf, the poles and 0 < x <= 1e-6 stay bit-exact. Other results can differ in the last bits, within the contract's bound.

Speedup:
- The region-check bench gave x1.298, x1.126, x1.219 and x1.232 on four runs. The machine was noisy, and a stray solver process from my own work was running during the first three.
- After that process ended, six alternating original/candidate runs gave x1.08 to x1.31, median about x1.26. The candidate was faster in all 12 alternating pairs I ran (6 before, 6 after). Expect roughly x1.2 to x1.25.

Checks:
- Lift: all stages OK (375 verified, 0 errors; executable code unchanged). Opt: all stages OK (463 verified, 0 errors; equiv OK).
- The crate's library tests pass on the candidate: 785 passed, 0 failed, 2 ignored. I did not run the integration tests in `tests/`.
- No `requires` on `digamma`, and no assume, admit or external_body in gamma.rs.

For review:
- This is an error-bound contract, not bit-exact equality. `ln`, `tan` and `floor` are black boxes, so the bound is relative to the library's own ln(z).
- `digamma_pos` has `#[verifier::rlimit(40)]`; it verifies in about 6 s.
- I reworded two comments in `digamma_pos` that claimed bit-identical z and exact additions, because the proof only shows z is x plus a whole number of steps up to rounding.
