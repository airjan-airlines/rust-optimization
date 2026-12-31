# onesample_birnbaum_tingey_onesided_pvalue: 1.5× faster, bit-identical

`src/stats_tests/ks_test.rs` in statrs 0.19.1 · merged as commit `55ca899` in the stacked crate

## What changed
The Birnbaum–Tingey sum computed **three `ln_factorial` values for every term** (n, j and n−j). A small helper now
computes each needed value **once into a compact table**, and the loop-invariant values `1 − d`, `j / n` and
the casts are computed once.

## What is proved
**Bit-identical** to the original (up to NaN payloads), under the frozen contract's `requires`. The table is
compact (at most 2·last + 2 entries), so the proof covers the whole domain of the contract, including huge n.

Verus proves that **both the original and the new code** meet the same frozen contract. Since the contract
pins the exact output bits, the two versions return identical bits on every input that meets the preconditions.

## Limits and assumptions
- **Precondition:** the frozen contract's `requires` (callers aren't checked).
- Black boxes: `ln_factorial`, `exp` and `ln`.
- I didn't re-benchmark this one myself. The number comes from the tool's 5-run benchmark (median ×1.50,
  worst ×1.36).

## Speed

| | Original | New | Speedup |
|---|---|---|---|
| Tool benchmark (agent's harness inputs, 5 runs) | 11236 ns | 7391 ns | ×1.50 (worst run ×1.36) |

My own inputs: Not re-measured (the tool's benchmark only).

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
