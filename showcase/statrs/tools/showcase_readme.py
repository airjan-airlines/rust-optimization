#!/usr/bin/env python3
"""Write README.md files for showcase/statrs/ (run after showcase.py)."""
import json
from pathlib import Path

OUT = Path(__file__).resolve().parents[1]  # showcase/statrs

N = {
"01-mann-whitney-exact-pvalue": dict(
  headline="75× faster, bit-identical, and it exposed an overflow bug in the original",
  idea="""The original computes the exact Mann–Whitney p-value by **enumerating every way to choose the smaller
sample's ranks**: C(n1+n2, k) combinations, so the cost grows exponentially. The new code **counts** the
combinations by U value with a dynamic-programming table (Gaussian binomial coefficients), which takes
polynomial time. It also turns the float comparison `u <= U` into a single integer threshold.""",
  claim="""For every input with n1, n2 ≥ 1 and C(n1+n2, min(n1,n2)) ≤ i32::MAX, the new function returns **exactly the
same f64 bits** as the original: `same(r, mwu_pvalue(u, n1, n2))`, where `mwu_pvalue` is the bound agent's
counting spec, and both the original and the new code are proved to meet it.""",
  limits="""- **Precondition:** C(n1+n2, k) ≤ i32::MAX. Past that the original's i32 counter overflows (a panic in debug builds,
  a wrong answer in release), so the two are *meant* to differ there. statrs's `mannwhitneyu` does not enforce
  this bound, so its callers aren't covered.
- **The bug (checked, not proved):** at 8 vs 60 samples, statrs's default method picks the exact path,
  C(68,8) ≈ 7.4 billion overflows, and it returns p = 1.0 after 15.6 s. The new code returns
  0.8985304617362622 in about 5 µs, which matches my independent Python DP to every digit. That comparison is a
  test, not part of the proof.
- `mwu_fraction_below` (a float fallback for counts too big for i64) can't be reached under the precondition.
  Verus proves it has no overflow and no out-of-bounds access, but not what it returns.""",
  mine="8 vs 40 samples: 842 ms → 3.4 µs. 10 vs 25: 550 ms → 2 µs. Bit-identical p-values on Less/Greater at 8v20, 8v30, 8v40 and 10v25.",
),
"02-checked-multinomial": dict(
  headline="up to 3.5× when counts repeat, bit-identical; about 10% slower when all counts differ",
  idea="""With 8 or more counts, the log-factorials go through a **16-slot cache on the stack**, so a repeated count
costs a lookup instead of an `ln_gamma` call. With fewer than 8 counts, the original loop runs unchanged.
The subtraction order is unchanged, so rounding is unchanged.""",
  claim="""The new function returns **exactly the same bits** as the original (the `exact` variant), assuming the counts sum to
at most u64::MAX. The key step: the proof shows that every cached value equals what `ln_factorial` would have
returned for that argument.""",
  limits="""- **Precondition:** the counts sum to at most u64::MAX (callers aren't checked).
- `ln_factorial` is a deterministic black box: the proof only uses "same input, same output".
- **Slower on some inputs:** 10–14% slower when all counts are distinct and ≤ 170, and 2–5% slower for many large,
  mostly distinct counts (the agent's own measurements). It's a win only when counts repeat.""",
  mine="16 small counts: ×1.24. 10 large counts with repeats: ×3.53. Both bit-identical.",
),
"03-hypergeometric-sf": dict(
  headline="2.2× faster, bit-identical",
  idea="""Each term of the sum used to cost **six `ln_factorial` calls**. The four varying arguments walk ranges of consecutive
integers, so the new code **builds one table of log-factorials up front** and looks them up, and hoists the
two that never change. The exponents are computed in blocks of 32 and then summed **in the original order**.""",
  claim="""`same(r, hyp_sf_exact(N, K, n, x))`: the new `sf` returns **exactly the bits** of the original's sum, assuming
successes ≤ population, draws ≤ population (the constructor already enforces both), and draws + successes ≤ u64::MAX.""",
  limits="""- **Precondition** as above (callers aren't checked).
- Black boxes: `ln_factorial` and `exp` (same input, same output). `Hypergeometric::cdf` is also listed, because it
  sits in the same impl block and was skipped (`external_body`). `sf` doesn't call it.
- The agent's first draft (a ratio recurrence with no factorials) **couldn't be proved**: it rounds differently,
  and proving an error bound needs real facts about `exp`'s accuracy. This 2.2× version replaced it.""",
  mine="(500, 200, 100), x=30: ×2.14. (2000, 700, 400), x=120: ×2.17. Both bit-identical.",
),
"04-hypergeometric-cdf": dict(
  headline="1.5–2× faster, bit-identical",
  idea="""`ln_factorial(successes)` and `ln_factorial(population − successes)` are now computed once instead of once per
term (that step alone gives ×1.5). The other four log-factorials per term go through a small **cache on the
stack**, because their arguments walk overlapping ranges. The terms are added in the original order.""",
  claim="""**Bit-identical** to the original (the frozen `exact` contract), under the same population/successes/draws
preconditions as `sf`. The agent also checked that a deliberately broken cache is **rejected** by Verus.""",
  limits="""- **Precondition** on the fields (callers aren't checked).
- Black boxes: `ln_factorial` and `exp`.
- It doesn't skip the zero terms below `min()`. That would be faster, but because `exp` is a black box, Verus
  can't prove those terms are zero.""",
  mine="(500, 200, 100), x=30: ×1.63. (2000, 700, 400), x=120: ×1.53. Both bit-identical.",
),
"05-binomial-entropy": dict(
  headline="1.7–3.2× faster (more for larger n), bit-identical",
  idea="""The old code folded over `self.pmf(x)`, which recomputed ln(p), ln(1−p), ln(n!) and two other log-factorials for every
term. The new code computes the constants once and reads ln(x!) and ln((n−x)!) **from a stack table** whose
size (32, 171, 1024 or 4096) is chosen from n. The order of float operations is unchanged.""",
  claim="""**Bit-identical** to the original (the `exact` variant), assuming n < u64::MAX or p ∈ {0, 1}. Without that
assumption the original's `n + 1` overflows.""",
  limits="""- **Precondition** as above (callers aren't checked).
- Black boxes: `ln_factorial`, `exp` and `ln`.
- **Stack use:** for n ≥ 1024 the table takes about 32 KiB of stack. For n ≥ 4096 it covers only part of the
  range, so the speedup shrinks.""",
  mine="n = 50: ×1.72. n = 500: ×3.18–3.25. Both bit-identical.",
),
"06-ks-onesample-pvalue": dict(
  headline="1.5× faster, bit-identical",
  idea="""The Birnbaum–Tingey sum computed **three `ln_factorial` values for every term** (n, j and n−j). A small helper now
computes each needed value **once into a compact table**, and the loop-invariant values `1 − d`, `j / n` and
the casts are computed once.""",
  claim="""**Bit-identical** to the original (up to NaN payloads), under the frozen contract's `requires`. The table is
compact (at most 2·last + 2 entries), so the proof covers the whole domain of the contract, including huge n.""",
  limits="""- **Precondition:** the frozen contract's `requires` (callers aren't checked).
- Black boxes: `ln_factorial`, `exp` and `ln`.
- I didn't re-benchmark this one myself. The number comes from the tool's 5-run benchmark (median ×1.50,
  worst ×1.36).""",
  mine="Not re-measured (the tool's benchmark only).",
),
"07-digamma": dict(
  headline="1.25× for large x, **slower for small x**. It's proved, but I wouldn't post it",
  idea="""The original shifts x up to 12 one step at a time, with one division per step. The new code shifts **in strides of 4**
with one division per stride ((2z+3)(a+b)/(ab)) and evaluates the tail series in **Estrin order**.""",
  claim="""This one is **not bit-identical**. It's proved against the `bound` variant: on every input (no preconditions),
the result is within a proved distance of the exact value. NaN, −∞, the poles and 0 < x ≤ 1e−6 are still
bit-identical.""",
  limits="""- The last bits can differ: in my run, the relative difference was 4e−16 to 6e−16.
- **The speed is input-dependent:** my benchmark has it at ×0.8–0.9 (slower) for x around 3–12, and ×1.25 only
  for large x. The tool's harness reported ×1.25. Both runs are in tens of nanoseconds, so it isn't a real win.""",
  mine="x = 0.37: ×1.00. x = 3.2: ×0.83. x = 11.5: ×0.80. x = 50: ×1.27. x = 1e6: ×1.25.",
),
}

TRUST = """Every result trusts the same base:

- **The IEEE-754 model** (`trusted/vopt_ieee64.rs`): how `+ − × ÷`, comparisons and casts behave on f64. It was checked against
  the hardware separately.
- **A few std specs** (`trusted/vopt_std_specs.rs`), e.g. `Option::map_or`.
- **Black boxes:** library functions like `exp`, `ln` and statrs's `ln_factorial` are treated as deterministic: same input,
  same output, and nothing else is assumed. That's why a rewrite can keep or cache those calls but can't
  remove them.
- **Verus and Z3 themselves.**

"Callers not checked" means the proof assumes the stated `requires`, and nobody checked that every caller in statrs
satisfies them.
"""


def main():
    rows = []
    for d in sorted(OUT.glob("0*")):
        m = json.loads((d / "meta.json").read_text())
        n = N[d.name]
        files = """| File | What it is |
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
"""
        agree = ("Verus proves that **both the original and the new code** meet the same frozen contract. Since the contract\n"
                 "pins the exact output bits, the two versions return identical bits on every input that meets the preconditions.") \
            if d.name != "07-digamma" else \
                ("Verus proves that **both the original and the new code** stay within the same frozen error bound of the exact\n"
                 "value. They aren't proved to return the same bits.")
        bounds = "bit-identical" if d.name != "07-digamma" else "within a proved error bound"
        text = f"""# {m['target']}: {n['headline']}

`{m['file']}` in statrs 0.19.1 · merged as commit `{m['commit']}` in the stacked crate

## What changed
{n['idea']}

## What is proved
{n['claim']}

{agree}

## Limits and assumptions
{n['limits']}

## Speed

| | Original | New | Speedup |
|---|---|---|---|
| Tool benchmark (agent's harness inputs, 5 runs) | {m['origNs']:.0f} ns | {m['candNs']:.0f} ns | ×{m['speedup']:.2f} (worst run ×{m['worst']:.2f}) |

My own inputs: {n['mine']}

## Files
{files}
Trusted base: see `../README.md`.
"""
        (d / "README.md").write_text(text)
        rows.append(f"| [{m['target']}]({d.name}/) | {n['headline']} | {bounds} |")

    index = f"""# statrs: proved speedups

An LLM agent optimized [statrs](https://github.com/statrs-dev/statrs) 0.19.1, and every change below was **proved
by Verus** to meet a contract written beforehand by a separate agent. That agent saw only the original code, never
the optimized version.

Each folder has the before/after code, the frozen spec, both proof files (original and optimized) with their
invariants and lemmas, and the agent's own notes.

| Function | Result | Contract |
|---|---|---|
{chr(10).join(rows)}

All 7 changes are applied together on top of statrs 0.19.1, and all of statrs's tests pass (785 unit + 193 other tests).

## How each result was produced
1. **Optimizer agent:** edits the crate freely.
2. **Draft check:** the original code is unchanged, outputs are compared on 5,000 generated inputs, and the draft must be at least 5% faster.
3. **Bound agent:** sees only the original and writes the contract (bit-identical, error-bounded, or both). It is then frozen.
4. **Prover agent:** adds Verus specs and proofs to the original ("lift") and to the optimized code. Both must verify
   against the frozen contract, and a check confirms the lift left the original's executable code unchanged.
5. **Finalize:** the proof annotations are stripped back to plain Rust, statrs's own tests run, and the benchmark is re-run.

## Trusted base
{TRUST}
## Caveats worth keeping in a post
- Speedups depend on the input; each folder lists the inputs used. `checked_multinomial` is slower on some inputs, and
  `digamma` isn't a real win.
- The Mann–Whitney bug (p = 1.0 at 8 vs 60) was found by testing, not by the proof.
- `showcase.py` and `showcase_readme.py` generated these files from the run folders, which aren't in git.

statrs is MIT-licensed; see `STATRS-LICENSE.md`. The code excerpts here come from it.
"""
    (OUT / "README.md").write_text(index)


main()
