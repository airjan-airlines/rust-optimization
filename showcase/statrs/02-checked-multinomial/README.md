# checked_multinomial: up to 3.5× when counts repeat, bit-identical; about 10% slower when all counts differ

`src/function/factorial.rs` in statrs 0.19.1 · merged as commit `c8324fe` in the stacked crate

## What changed
With 8 or more counts, the log-factorials go through a **16-slot cache on the stack**, so a repeated count
costs a lookup instead of an `ln_gamma` call. With fewer than 8 counts, the original loop runs unchanged.
The subtraction order is unchanged, so rounding is unchanged.

## What is proved
The new function returns **exactly the same bits** as the original (the `exact` variant), assuming the counts sum to
at most u64::MAX. The key step: the proof shows that every cached value equals what `ln_factorial` would have
returned for that argument.

Verus proves that **both the original and the new code** meet the same frozen contract. Since the contract
pins the exact output bits, the two versions return identical bits on every input that meets the preconditions.

## Limits and assumptions
- **Precondition:** the counts sum to at most u64::MAX (callers aren't checked).
- `ln_factorial` is a deterministic black box: the proof only uses "same input, same output".
- **Slower on some inputs:** 10–14% slower when all counts are distinct and ≤ 170, and 2–5% slower for many large,
  mostly distinct counts (the agent's own measurements). It's a win only when counts repeat.

## Speed

| | Original | New | Speedup |
|---|---|---|---|
| Tool benchmark (agent's harness inputs, 5 runs) | 175 ns | 65 ns | ×2.71 (worst run ×2.70) |

My own inputs: 16 small counts: ×1.24. 10 large counts with repeats: ×3.53. Both bit-identical.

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
