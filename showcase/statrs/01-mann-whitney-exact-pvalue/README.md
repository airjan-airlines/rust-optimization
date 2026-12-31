# calc_mwu_exact_pvalue: 75× faster, bit-identical, and it exposed an overflow bug in the original

`src/stats_tests/mannwhitneyu.rs` in statrs 0.19.1 · merged as commit `29c902e` in the stacked crate

## What changed
The original computes the exact Mann–Whitney p-value by **enumerating every way to choose the smaller
sample's ranks**: C(n1+n2, k) combinations, so the cost grows exponentially. The new code **counts** the
combinations by U value with a dynamic-programming table (Gaussian binomial coefficients), which takes
polynomial time. It also turns the float comparison `u <= U` into a single integer threshold.

## What is proved
For every input with n1, n2 ≥ 1 and C(n1+n2, min(n1,n2)) ≤ i32::MAX, the new function returns **exactly the
same f64 bits** as the original: `same(r, mwu_pvalue(u, n1, n2))`, where `mwu_pvalue` is the bound agent's
counting spec, and both the original and the new code are proved to meet it.

Verus proves that **both the original and the new code** meet the same frozen contract. Since the contract
pins the exact output bits, the two versions return identical bits on every input that meets the preconditions.

## Limits and assumptions
- **Precondition:** C(n1+n2, k) ≤ i32::MAX. Past that the original's i32 counter overflows (a panic in debug builds,
  a wrong answer in release), so the two are *meant* to differ there. statrs's `mannwhitneyu` does not enforce
  this bound, so its callers aren't covered.
- **The bug (checked, not proved):** at 8 vs 60 samples, statrs's default method picks the exact path,
  C(68,8) ≈ 7.4 billion overflows, and it returns p = 1.0 after 15.6 s. The new code returns
  0.8985304617362622 in about 5 µs, which matches my independent Python DP to every digit. That comparison is a
  test, not part of the proof.
- `mwu_fraction_below` (a float fallback for counts too big for i64) can't be reached under the precondition.
  Verus proves it has no overflow and no out-of-bounds access, but not what it returns.

## Speed

| | Original | New | Speedup |
|---|---|---|---|
| Tool benchmark (agent's harness inputs, 5 runs) | 49589 ns | 663 ns | ×75.32 (worst run ×70.51) |

My own inputs: 8 vs 40 samples: 842 ms → 3.4 µs. 10 vs 25: 550 ms → 2 µs. Bit-identical p-values on Less/Greater at 8v20, 8v30, 8v40 and 10v25.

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
