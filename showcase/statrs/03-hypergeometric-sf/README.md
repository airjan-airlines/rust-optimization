# Hypergeometric::sf: 2.2× faster, bit-identical

`src/distribution/hypergeometric.rs` in statrs 0.19.1 · merged as commit `0656df1` in the stacked crate

## What changed
Each term of the sum used to cost **six `ln_factorial` calls**. The four varying arguments walk ranges of consecutive
integers, so the new code **builds one table of log-factorials up front** and looks them up, and hoists the
two that never change. The exponents are computed in blocks of 32 and then summed **in the original order**.

## What is proved
`same(r, hyp_sf_exact(N, K, n, x))`: the new `sf` returns **exactly the bits** of the original's sum, assuming
successes ≤ population, draws ≤ population (the constructor already enforces both), and draws + successes ≤ u64::MAX.

Verus proves that **both the original and the new code** meet the same frozen contract. Since the contract
pins the exact output bits, the two versions return identical bits on every input that meets the preconditions.

## Limits and assumptions
- **Precondition** as above (callers aren't checked).
- Black boxes: `ln_factorial` and `exp` (same input, same output). `Hypergeometric::cdf` is also listed, because it
  sits in the same impl block and was skipped (`external_body`). `sf` doesn't call it.
- The agent's first draft (a ratio recurrence with no factorials) **couldn't be proved**: it rounds differently,
  and proving an error bound needs real facts about `exp`'s accuracy. This 2.2× version replaced it.

## Speed

| | Original | New | Speedup |
|---|---|---|---|
| Tool benchmark (agent's harness inputs, 5 runs) | 4321 ns | 2133 ns | ×2.21 (worst run ×2.02) |

My own inputs: (500, 200, 100), x=30: ×2.14. (2000, 700, 400), x=120: ×2.17. Both bit-identical.

## Files
| File | What it is |
|---|---|
| `before.rs` | The changed functions as they were in statrs 0.19.1 (plain Rust) |
| `after.rs` | The same functions after the change (plain Rust, as merged) |
| `change.diff` | Whole-function diff of the merged change |
| `contract.md` / `contract.json` | The **frozen spec**, written by an independent agent before the prover started, which the prover couldn't edit, with the spec helpers and that agent's rationale |
| `proof/original_lifted.rs` | The **original** code, with Verus specs and proofs added (the executable code is unchanged; a check confirms it) |
| `proof/optimized_proved.rs` | The **optimized** code, with its loop invariants, lemmas and proofs |
| `proof/*_annotations.txt` | Just the proof-carrying lines (`requires`, `ensures`, `invariant`, `proof fn`, `assert`…) with line numbers |
| `agent-report.md` | The prover agent's own account of what it did. It's useful context, but the checks are what count |
| `meta.json` | Tool measurements, trusted specs, black boxes, run ids |

Trusted base: see `../README.md`.
