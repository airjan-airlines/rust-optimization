# Hypergeometric::cdf: 1.5–2× faster, bit-identical

`src/distribution/hypergeometric.rs` in statrs 0.19.1 · merged as commit `35073d7` in the stacked crate

## What changed
`ln_factorial(successes)` and `ln_factorial(population − successes)` are now computed once instead of once per
term (that step alone gives ×1.5). The other four log-factorials per term go through a small **cache on the
stack**, because their arguments walk overlapping ranges. The terms are added in the original order.

## What is proved
**Bit-identical** to the original (the frozen `exact` contract), under the same population/successes/draws
preconditions as `sf`. The agent also checked that a deliberately broken cache is **rejected** by Verus.

Verus proves that **both the original and the new code** meet the same frozen contract. Since the contract
pins the exact output bits, the two versions return identical bits on every input that meets the preconditions.

## Limits and assumptions
- **Precondition** on the fields (callers aren't checked).
- Black boxes: `ln_factorial` and `exp`.
- It doesn't skip the zero terms below `min()`. That would be faster, but because `exp` is a black box, Verus
  can't prove those terms are zero.

## Speed

| | Original | New | Speedup |
|---|---|---|---|
| Tool benchmark (agent's harness inputs, 5 runs) | 1727 ns | 883 ns | ×1.96 (worst run ×1.90) |

My own inputs: (500, 200, 100), x=30: ×1.63. (2000, 700, 400), x=120: ×1.53. Both bit-identical.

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
