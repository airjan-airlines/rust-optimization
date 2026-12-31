# statrs: proved speedups

An LLM agent optimized [statrs](https://github.com/statrs-dev/statrs) 0.19.1, and every change below was **proved
by Verus** to meet a contract written beforehand by a separate agent. That agent saw only the original code, never
the optimized version.

Each folder has the before/after code, the frozen spec, both proof files (original and optimized) with their
invariants and lemmas, and the agent's own notes.

| Function | Result | Contract |
|---|---|---|
| [calc_mwu_exact_pvalue](01-mann-whitney-exact-pvalue/) | 75× faster, bit-identical, and it exposed an overflow bug in the original | bit-identical |
| [checked_multinomial](02-checked-multinomial/) | up to 3.5× when counts repeat, bit-identical; about 10% slower when all counts differ | bit-identical |
| [Hypergeometric::sf](03-hypergeometric-sf/) | 2.2× faster, bit-identical | bit-identical |
| [Hypergeometric::cdf](04-hypergeometric-cdf/) | 1.5–2× faster, bit-identical | bit-identical |
| [Binomial::entropy](05-binomial-entropy/) | 1.7–3.2× faster (more for larger n), bit-identical | bit-identical |
| [onesample_birnbaum_tingey_onesided_pvalue](06-ks-onesample-pvalue/) | 1.5× faster, bit-identical | bit-identical |
| [digamma](07-digamma/) | 1.25× for large x, **slower for small x**. It's proved, but I wouldn't post it | within a proved error bound |

All 7 changes are applied together on top of statrs 0.19.1, and all of statrs's tests pass (785 unit + 193 other tests).

## How each result was produced
1. **Optimizer agent:** edits the crate freely.
2. **Draft check:** the original code is unchanged, outputs are compared on 5,000 generated inputs, and the draft must be at least 5% faster.
3. **Bound agent:** sees only the original and writes the contract (bit-identical, error-bounded, or both). It is then frozen.
4. **Prover agent:** adds Verus specs and proofs to the original ("lift") and to the optimized code. Both must verify
   against the frozen contract, and a check confirms the lift left the original's executable code unchanged.
5. **Finalize:** the proof annotations are stripped back to plain Rust, statrs's own tests run, and the benchmark is re-run.

## Trusted base
Every result trusts the same base:

- **The IEEE-754 model** (`trusted/vopt_ieee64.rs`): how `+ − × ÷`, comparisons and casts behave on f64. It was checked against
  the hardware separately.
- **A few std specs** (`trusted/vopt_std_specs.rs`), e.g. `Option::map_or`.
- **Black boxes:** library functions like `exp`, `ln` and statrs's `ln_factorial` are treated as deterministic: same input,
  same output, and nothing else is assumed. That's why a rewrite can keep or cache those calls but can't
  remove them.
- **Verus and Z3 themselves.**

"Callers not checked" means the proof assumes the stated `requires`, and nobody checked that every caller in statrs
satisfies them.

## Caveats worth keeping in a post
- Speedups depend on the input; each folder lists the inputs used. `checked_multinomial` is slower on some inputs, and
  `digamma` isn't a real win.
- The Mann–Whitney bug (p = 1.0 at 8 vs 60) was found by testing, not by the proof.
- `showcase.py` and `showcase_readme.py` generated these files from the run folders, which aren't in git.

statrs is MIT-licensed; see `STATRS-LICENSE.md`. The code excerpts here come from it.
