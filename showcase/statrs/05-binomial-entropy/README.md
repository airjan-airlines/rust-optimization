# Binomial::entropy: 1.7–3.2× faster (more for larger n), bit-identical

`src/distribution/binomial/mod.rs` in statrs 0.19.1 · merged as commit `9715f4d` in the stacked crate

## What changed
The old code folded over `self.pmf(x)`, which recomputed ln(p), ln(1−p), ln(n!) and two other log-factorials for every
term. The new code computes the constants once and reads ln(x!) and ln((n−x)!) **from a stack table** whose
size (32, 171, 1024 or 4096) is chosen from n. The order of float operations is unchanged.

## What is proved
**Bit-identical** to the original (the `exact` variant), assuming n < u64::MAX or p ∈ {0, 1}. Without that
assumption the original's `n + 1` overflows.

Verus proves that **both the original and the new code** meet the same frozen contract. Since the contract
pins the exact output bits, the two versions return identical bits on every input that meets the preconditions.

## Limits and assumptions
- **Precondition** as above (callers aren't checked).
- Black boxes: `ln_factorial`, `exp` and `ln`.
- **Stack use:** for n ≥ 1024 the table takes about 32 KiB of stack. For n ≥ 4096 it covers only part of the
  range, so the speedup shrinks.

## Speed

| | Original | New | Speedup |
|---|---|---|---|
| Tool benchmark (agent's harness inputs, 5 runs) | 22846 ns | 12092 ns | ×1.89 (worst run ×1.89) |

My own inputs: n = 50: ×1.72. n = 500: ×3.18–3.25. Both bit-identical.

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
