# IEEE 754 floats for Verus

The agent rewrites `f64` and `f32` code, and Verus proves the new code is correct. Verus alone
treats float operations as unknown functions, so we supply a model of IEEE 754:
- binary64 (`f64`): `python/vopt/crate/ieee64.rs` (symlinked here as `ieee64.rs`);
- binary32 (`f32`): `python/vopt/crate/ieee32.rs`, **generated** from ieee64.rs by `gen_ieee32.py`.
  The script swaps the format constants (mantissa 52 → 23 bits, exponent 11 → 8 bits, bias
  1023 → 127, ...) and adds a `32` suffix to every name (`fval32`, `same32`, `fadd32`,
  `lemma_mul_half32`, ...). It also adds the `f32 as f64` (exact) and `f64 as f32` (rounded) casts.
  Every definition and proof is written once; a test fails if ieee32.rs drifts from ieee64.rs.

We did not change IEEE itself. The hardware follows IEEE, so any other rule would be unsound.
The model *is* the standard, written as Verus specs.

## How it is built

All of this is on our side. Verus itself is unchanged.

| Section | What | Trusted? |
|---|---|---|
| 1. Encoding | `fval(x)`, the exact real value of a float, read off its bits; NaN, ∞, sign | no (definitions) |
| 2. Rounding | round-to-nearest-ties-to-even, stated as "the closest float, ties to even mantissa" | no (definitions) |
| 3. Semantics | the result of every operation, including NaN, ±∞, ±0, overflow (IEEE 754-2019 §4–7) | no (definitions) |
| 4a. Rust = IEEE | 24 rules: Rust's `+ − × ÷`, `sqrt`, `mul_add`, `abs`, negation, `== != < <= > >=` and int↔f64 casts behave as section 3 says | **yes** |
| 4b. Number facts | 14 facts about the set of f64 values (nearest float exists and is unique, spacing, grid, TwoSum, Sterbenz, …) | **yes** |
| 5. Derived | error bounds, monotonicity, symmetry, exactness rules, exact spec functions, rewrite rules | no (113 items proved per format, 0 admits) |
| 6. f32 only | `f32 as f64` is exact; `f64 as f32` rounds to nearest-even | **yes** (2 rules) |

Rust's one source of non-determinism (RFC 3514) is the bit pattern of a NaN result. The model
says only "it is a NaN", and `same(a, b)` treats any two NaNs as equal.

## Two kinds of contract

1. **Bit-exact (default).** The contract `ensures same(r, fdiv(fadd(a, b), 2.0f64))` says the
   result is exactly the IEEE result of `(a + b) / 2.0`, for every input, NaN and ∞ included.
   With `broadcast use group_ieee64;` the original code proves this with **no proof text at all**.
   A candidate proves it with rewrite lemmas, e.g. `lemma_mul_half` (`x * 0.5 == x / 2.0`).
2. **Error bound (opt-in: `vopt region --float-tolerance`).** The contract
   `ensures rabs(fval(r) - exact) <= B` lets the candidate return a different float within B.
   This allows reassociation, multiple accumulators and FMA. The original must be proved within
   B too. Each accepted bound is listed in the result for a human to review, and the output
   comparison tolerates differences only for outputs that have such a bound.

### Who chooses the bound

By default the agent that optimizes also writes the bound it proves, so it could pick a loose
one. Two modes take that choice away from it.

**`--bound-agent`: optimize first, then an independent agent fixes the contracts.**
1. Phase 1 (optimizing agent): plain-Rust changes in the candidate, no proofs. It is told to make
   the optimizations that fit the domain, float reordering included. `region-check --phase draft`
   checks the original is unchanged, finds the changed and observable functions, reports output
   differences (information only) and benchmarks.
2. If the candidate is not faster, stop; the bound agent is not called.
3. The bound agent (`--bound-model`, default `--model`) gets exactly the observable changed
   functions and a copy of the ORIGINAL crate with the harness removed. It never sees the
   candidate or the optimizing agent's work. It writes each function's domain (`requires`) and
   error bound or bit-exact contract (`ensures`), plus helpers and a rationale.
4. Phase 2 (optimizing agent): lift the original with the frozen contracts and prove both versions.
   If it changes another observable function, the check tells it to run `vopt region-bound`,
   which asks the bound agent about that function only.

A function's contract, once frozen, never changes during the run: asking again only covers
functions the bound agent has not seen, so changing approach cannot re-roll a bound.

**`--float-bound-file spec.json`: a human writes the contract in advance** (bound first).

Either way, the `frozen-bounds` lift stage rejects a lifted original unless it has exactly the
frozen `requires`, every frozen `ensures` clause and the helpers verbatim, and nothing in the
crate redefines or imports another item named like one the contract uses (a local `fn U()` would
quietly redefine the unit roundoff). The boundary check keeps the candidate's contract identical to
the original's; with `--bound-agent`, every observable changed function must also have been through
the bound agent. If the original cannot be proved within a bound, the target fails.

Tested: unit tests in `python/tests/test_bounds.py`; on the `sum3` fixture a looser bound, an extra
precondition, a redefined `U()`, an edited helper and a candidate that loosens its own copy are
rejected. Optimize-first, with the real bound agent (gpt-6-astra; the optimizing agent's part done
by hand): the bound agent was asked about `sum3` only, froze `|a|+|b|+|c| <= MAXF/(1+U)` and a
3U error bound, and both `(a+b)+c` and `a+(b+c)` were proved against it. Changing `midpoint` as well
made the check ask for `region-bound`, which froze `midpoint` (bit-exact) and left `sum3` unchanged.

## Results

Benchmarks (`./run.sh`; each verifies in about 2 s including the library):

| File | What is proved |
|---|---|
| b2_half, b3_double, b4_cse | `x/2.0 → x*0.5`, `x+x → x*2.0`, reusing `x*y`: same float (finite inputs) |
| b7_exact_all | `x*2.0 = x+x`, `x/2.0 = x*0.5`, `x−y = x+(−y)` for **all** inputs |
| b8_special | `x*1.0 = x` and `x+(−0.0) = x` for all inputs; `x+0.0 ≠ x` (−0.0 case); NaN comparisons false; `∞*0 = NaN` |
| b12_auto | nested originals (`(a+b)/2.0`, `(a*x+b)*x+c`) prove bit-exact contracts with no proof text |
| b5_sum3_tight | `(a+b)+c ↔ a+(b+c)`, both within `2u·Σ\|x\|` |
| b6_sum_loop | 1 accumulator → 2 accumulators, both within `2n·u·Σ\|x\|` |
| b9_fma | `a*b+c ↔ a.mul_add(b,c)`, both within `3u(\|ab\|+\|c\|) + 2η` |
| b10_cast | `(a as f64)+(b as f64) → ((a+b) as f64)` for i32: same float |
| b11_two_sum | TwoSum is error-free: `s + e == a + b` exactly |
| b13_f32 | f32: `x/2.0 → x*0.5` and `x+x → x*2.0` for all inputs; `(x as f64) as f32 == x`; `(a+b)+c ↔ a+(b+c)` within `2u·Σ\|x\|` (u = 2^-24) |
| b1_sum3 | baseline with the older textbook model (`fmodel.rs`) |
| x1_mid_wrong | **expected to fail:** `(a+b)/2 → a*0.5+b*0.5` is wrong (5e-324 → 0; MAX → MAX instead of ∞) |

The pipeline was tested end to end on a fixture crate, without the LLM:
- Bit-exact run: `(a + b) * 0.5` and `a + -b` are accepted, and the patch is plain Rust.
  `a*0.5 + b*0.5` is rejected. `-(b − a)` is rejected too, because it gives −0.0 where the
  original gives +0.0.
- Error-bound run: the contract is rejected without the flag. With the flag, `a + (b + c)` is
  accepted. 77 of 500 outputs differ in the last bits, which the proved bound allows.
- f32 run: `x / 2.0 → x * 0.5` and `a - b → a + -b` accepted; `-(b - a)` rejected.

## Is the trusted part right? (`validate/`)

`gen.rs` (f64) and `gen32.rs` (f32, plus the f32 ↔ f64 casts) run every operation in Rust (`-O`)
on random and edge inputs and print the bits. `validate_ieee.py` checks f64; `--f32` checks f32.
`validate_ieee.py` predicts each result from a line-by-line transcription of sections 1–3, with
its own nearest-even search rather than Python's float rounding. It also checks the section 4b
facts.

200,000 cases per operation all match, as do about 1.2M rounding facts. Seven deliberately wrong
rules are all caught (round-toward-zero, `-0 + -0 = +0`, `x*0.1 = x/10`, `sqrt(-0) = +0`, FMA as
two roundings, `NaN < 1`, `as` rounding down). This is strong evidence for the trusted part, not
a proof of it. It was tested on arm64 only.

## Proof scope (for honest claims)

- **Covered:** `f64` and `f32` with round-to-nearest-even, which is Rust's only mode.
- **Not covered:**
  - `powi`, `sin`, `exp` and other library functions (not correctly rounded and platform
    dependent; treat them as black boxes);
  - fast-math;
  - x87 80-bit arithmetic (not used by Rust on x86-64 or arm64).
- **Verus gap:** `-x` cannot be verified, because vstd gives floats no negation precondition.
  Write `vopt_fneg(x)`; erasure turns it back into `-x`. This could be a small vstd PR.
- **Error-bound claims** say "both versions are within B of exact math", not "same result".

## Next

- Mechanize the 4b facts (spacing, Sterbenz, TwoSum) from the bit definition, to shrink the trusted part.
- Run the agent on a real float-heavy target.
