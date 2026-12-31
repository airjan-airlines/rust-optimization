# digamma: 1.25× for large x, **slower for small x**. It's proved, but I wouldn't post it

`src/function/gamma.rs` in statrs 0.19.1 · merged as commit `79a3cc6` in the stacked crate

## What changed
The original shifts x up to 12 one step at a time, with one division per step. The new code shifts **in strides of 4**
with one division per stride ((2z+3)(a+b)/(ab)) and evaluates the tail series in **Estrin order**.

## What is proved
This one is **not bit-identical**. It's proved against the `bound` variant: on every input (no preconditions),
the result is within a proved distance of the exact value. NaN, −∞, the poles and 0 < x ≤ 1e−6 are still
bit-identical.

Verus proves that **both the original and the new code** stay within the same frozen error bound of the exact
value. They aren't proved to return the same bits.

## Limits and assumptions
- The last bits can differ: in my run, the relative difference was 4e−16 to 6e−16.
- **The speed is input-dependent:** my benchmark has it at ×0.8–0.9 (slower) for x around 3–12, and ×1.25 only
  for large x. The tool's harness reported ×1.25. Both runs are in tens of nanoseconds, so it isn't a real win.

## Speed

| | Original | New | Speedup |
|---|---|---|---|
| Tool benchmark (agent's harness inputs, 5 runs) | 849 ns | 675 ns | ×1.25 (worst run ×1.24) |

My own inputs: x = 0.37: ×1.00. x = 3.2: ×0.83. x = 11.5: ×0.80. x = 50: ×1.27. x = 1e6: ×1.25.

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
