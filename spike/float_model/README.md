# Float model spike: proving float rewrites in Verus

Goal: let the agent rewrite `f64` code and have Verus prove the new code is as good as the old one.
Verus only treats floats as opaque, so we add our own model of IEEE arithmetic. The question is which
model proves the most useful rewrites while trusting the least.

We did not change IEEE itself. The hardware follows IEEE, so a different rule would be unsound.
What we "tuned" is the rule set we trust about IEEE.

## The model

- `fval(x)` is the exact real value of a float. It is **defined** from the float's bits
  (sign, exponent, mantissa), so it is not trusted. `validate.py` checks it equals the true value.
- The trusted part is a small set of rounding axioms. Two variants:

| variant | file | what it says about `x op y` |
|---|---|---|
| Textbook (M0) | `fmodel.rs` | result is within `u·|exact| (+ tiny subnormal term)` of the exact answer |
| Rounding function (new) | `fmodel_r.rs` | result **equals** `rnd(exact)`, where `rnd` is one fixed rounding function; plus facts about `rnd` |

Facts about `rnd` in the rounding-function variant:

- **Error bounds.** Both `u` and the tighter `u/(1+u)` (Jeannerod–Rump). A sum of two floats has no subnormal term.
- **Exactness.** A representable value rounds to itself, doubling is exact, and Sterbenz subtraction is exact.
- **Shape.** `rnd` is monotone and symmetric (`rnd(-r) = -rnd(r)`).
- **Equality.** Two finite floats with the same nonzero value are the same float.

The main finding is that **"rounding is a function" is the right change.** The textbook model can only say
two programs are *close*. Saying "the result is `rnd(exact)`" means two programs that compute the same
exact real get the **same float**, so the proof shows they are bit-identical. That covers
common-subexpression elimination, `x/2.0 → x*0.5` and `x+x → x*2.0`. The tight constant `u/(1+u)` tightens
the reassociation bounds.

## Results (`./run.sh`)

| benchmark | rewrite proved | claim | verified | admits | time |
|---|---|---|---|---|---|
| b1_sum3 (textbook) | `(a+b)+c` | within `3u·Σ|x|` of the exact sum | 9 | 1 (a constant fact) | 0.7s |
| b2_half | `x/2.0 → x*0.5` | **same value** | 20 | 0 | 0.6s |
| b3_double | `x+x → x*2.0` | **same value** | 17 | 0 | 0.6s |
| b4_cse | `x*y + x*y → p=x*y; p+p` | **same value** | 21 | 0 | 0.6s |
| b5_sum3_tight | `(a+b)+c ↔ a+(b+c)` | both within `2u·Σ|x|` (tight constant) | 25 | 0 | 0.7s |
| b6_sum_loop | 1 accumulator → 2 accumulators (even/odd) | both within `2n·u·Σ|x|` | 50 | 0 | 1.3s |

The b6 result is the one most useful in practice. Splitting a sum loop into independent accumulators is a
standard speedup (it breaks the add dependency chain), and it is proved here against the **same** error
contract as the plain loop. That fits the pipeline: original and candidate share one frozen contract.

Wrong rewrites are not provable. `x/10.0 → x*0.1` is false on hardware (`3*0.1 = 0.30000000000000004`,
but `3/10.0 = 0.3`), and the model gives no way to prove it, because `fval(0.1) ≠ 1/10`.

## Is the trusted base right? (`python3 validate.py 300000`)

Every axiom is tested against this machine's real `f64` arithmetic, using exact fractions. The tests
use 300k samples plus edge cases: subnormals, values near overflow, random bit patterns, and close
values for cancellation. All axioms hold.

Negative controls (`err ≤ u/2·|r|`, which is too tight) **fail** as expected, which shows the checker
can find violations. The tests are evidence for the axioms, not a proof of them.

## Proof scope

- What is proved: round-to-nearest-even `f64` with `+ − × ÷`, finite inputs, and no overflow
  (the contracts state input-size limits).
- What is not covered: NaN/inf behaviour, FMA, `-ffast-math`, or x87 extended precision.
  Rust on ARM64 and x86-64 SSE uses exact IEEE binary64, which matches the model.
- Error contracts compare against the exact real-number answer. "Within `2n·u·Σ|x|`" is a guarantee
  for both versions, not a claim that they return the same bits.

## Next

- Move `fmodel_r.rs` into the pipeline as a trusted file, as with `vopt_atomic.rs`, and add prompt guidance.
- Add FMA (`mul_add`) and TwoSum (compensated sums). The TwoSum identity already passes `validate.py`.
- Add Horner vs naive polynomial and dot products.
