# Future directions

Written 2026-12-20. These are ideas, not commitments. Each one says what it is, what it would cost, and what it unlocks.
Status of what is already built: `verus-codebase-decisions.md` and `verus-expansion-decisions.md`.

---

## 1. Concurrency: "same atomic trace" (replaces B3-a's "extract the pure parts") — BUILT 2026-12-20

Built in region mode: trusted wrappers in `python/vopt/crate/atomic_trace.rs` (installed as `vopt_atomic.rs`), the shim + `_vopt_traced` pattern, ghost folding in the erasure check, a MIR-based ban on direct atomic calls in `verus!` code, and `Trace::new` allowed only in shims. Tested on a fixture: swapped atomic operations and an extra direct store are rejected, a correct rewrite is proved and spliced back as plain Rust. Not yet: fences, `AtomicPtr`, `fetch_update`. Design notes below are kept for reference.

**Idea.** In both copies, every atomic operation goes through a small trusted wrapper:
- a load returns "the next value from the environment" (Verus knows nothing else about it);
- a store, CAS or fetch-op appends `(which atomic, which op, argument, ordering)` to a ghost log.

The contract of a changed function says: given the same loaded values, the candidate performs **exactly the same sequence of atomic operations with the same arguments and orderings**, and returns the same result. Everything between atomic operations is proved, so the arithmetic can change freely.

**Why it's sound.** Other threads only see this thread through its atomic operations. If those are identical, no interleaving can tell the two versions apart.

**Cost (medium).**
- The wrapper module goes in the reviewed std specs.
- A source rewrite: `x.load(o)` becomes `vopt_atomic::load(&x, o)` in the proof copies, then is mapped back for the plain-Rust patch.
- A "same trace" contract template for the agent.

**Limit.** The agent can't reorder, merge or drop atomic operations, or weaken orderings. Those are the hard concurrency optimizations, and they stay out of scope.

**Unlocks.** Audio threads in rust-dos, concurrent parts of qdrant.

## 2. Stress tests after the patch (replaces B3-d's Loom) — BUILT 2026-12-20

- **Loom:** skip it. It checks interleavings of changed atomic code, and with direction 1 no atomic operation can change. It also needs `cfg(loom)` support in the crate, which none of the targets have.
- **Stress run:** cheap (~30 lines). Run the crate's own multithreaded tests N times (say 50) on the patched code. It catches anything outside the proof.

## 3. rust-analyzer

Two uses, in order of value:
1. **Exact boundary.** `rust-analyzer scip .` writes a full cross-reference index in one command. Reading it would replace the name-based "who calls whom" in `vlab region-check`. Two `get`s would no longer be confused, and trait calls would resolve to their real implementations. Result: fewer unnecessary contracts for the agent to write.
2. **Agent navigation.** `vopt refs` / `vopt def` commands backed by the same index.

**When.** Only after a real-crate run shows the agent wasting steps searching, or the boundary asking for pointless contracts. The one gpt-6 run so far (fixture, 16 steps) had no navigation trouble. Cost: about half a day for the index reader.

## 4. Floats — 4a and 4b BUILT 2026-12-21, f32 too (branch `verus-floats`)

**Status.** `python/vopt/crate/ieee64.rs` is a full IEEE 754 binary64 model for Verus: values from
bits, round-to-nearest-even, NaN, infinities, signed zeros, overflow, `+ - * /`, `sqrt`, `mul_add`,
`abs`, negation, comparisons and int/f64 casts. `ieee32.rs` is the same model for f32, generated
from it by `gen_ieee32.py` (plus f32 ↔ f64 casts). It subsumes 4a: the exact spec functions
(`fadd`, `fmul`, ...) give bit-exact contracts. Error-bound contracts are a human opt-in
(`--float-tolerance`), and each accepted bound is listed in the result. The trusted part is
validated against the hardware (`spike/float_model/validate/`). Details and results:
`spike/float_model/README.md`. 4c (a `by (float)` mode in Verus) is still open; one small vstd gap
turned up (no negation precondition for floats, so `-x` cannot be verified).

What Verus had before this (tested 2026-12-17):
- **Spec type `real`:** an exact real-number spec type, which works (for example `0 < a < b ⇒ a² < b²` proved with `nonlinear_arith`).
- **Float arithmetic:** float `+ - * /` are uninterpreted relations (`add_ensures`). Nothing can be proved about the results, even with `by (bit_vector)`; "`x*y` computed twice is equal" fails.
- **Bit-level float facts:** only `is_nan`, `is_finite`, `to_bits`.
- **Z3:** Z3 has an IEEE float theory (`fp.add`, `fp.to_real`, ...), and the Verus binary contains those names, but they are not connected to Rust's `f32`/`f64`.

### 4a. Determinism axiom (small, do first)

One trusted rule: the same float operation on the same non-NaN inputs gives the same result.

**Unlocks exact equality** for rewrites that keep the same float operations in the same order:
- control flow and loop restructuring;
- removing duplicate work;
- integer parts of float code.

Reassociation and FMA are still not provable.

### 4b. IEEE rounding model as a Verus library (the paper-worthy piece)

The standard textbook model (Higham), written as roughly 10 to 20 trusted axioms over `real`:
- every finite `f64` has an exact real value `val(x)`;
- `o = a ⊕ b` with a finite result means `val(o) == round(val(a) + val(b))`;
- `|round(r) − r| ≤ 2⁻⁵³·|r| + 2⁻¹⁰⁷⁵`, with the subnormal term;
- explicit cases for overflow, NaN, −0, FMA.

**Claim shape.** "Candidate and original differ by at most ε, for inputs in [a, b]." This is weaker than equality and must be reported as such.

**Proof recipe for a rewrite** (for example reordering a sum):
1. Prove both versions equal over the reals.
2. Bound each version's rounding error.
3. Conclude `|cand − orig| ≤ err(cand) + err(orig)`.

**Alternative for step 2.** Use FPTaylor or Daisy, both published tools, for the bound instead of Verus proofs. That shrinks our trusted base, but they handle straight-line code well and loops poorly.

**Cost and risks.**
- About 1 to 2 weeks for the model.
- One wrong axiom would make false proofs possible. Mitigation: test every axiom against the hardware with millions of random inputs (cheap), and cross-check against Z3's float theory offline.
- The hard part is the proofs: errors accumulate through loops, Z3 is weak at nonlinear real arithmetic, and agent success will be lower than on integer code.
- Every result needs an input range that the agent states and we can't fully check (same issue as conditional proofs).

**First targets.** Small numeric kernels: GUS `Voice::sample()` interpolation, distance and score helpers in qdrant.

### 4c. Extend Verus itself: `by (float)` (an upstream contribution)

Connect Rust's `f32`/`f64` operations to Z3's IEEE float theory, as a proof mode like the existing `by (bit_vector)`.

- **What it gives:** exact bit-level float equality with nothing extra trusted: `x*2.0 == x+x`, computed-once equals computed-twice, exact reorderings.
- **What it doesn't give:** error bounds (that's 4b).
- **Limits:** Z3 decides floats by bit-blasting, so 64-bit multiply and divide time out easily. Small straight-line code only.
- **Cost:** weeks, mostly learning Verus internals (VIR → AIR → SMT). The `bit_vector` mode is the template.
- **Precedent:** Stainless (the Scala verifier) added float support this way using Bitwuzla ([arXiv 2601.14059](https://www.arxiv.org/pdf/2601.14059)).
- **First step:** ask the Verus maintainers (GitHub discussion or Zulip) whether they have plans. The float operation names in the binary suggest some groundwork exists.
- **Value:** a merged Verus PR is valuable on its own, independent of this pipeline.

### 4d. Library math functions (`sin`, `exp`, `ln`, `pow`, ...) — NOT DONE

IEEE does not require these to be correctly rounded. Rust calls the platform's math library,
and its documentation leaves their precision unspecified, so macOS, glibc and musl give
different answers. Three levels:

| Level | What it allows | Cost | Catch |
|---|---|---|---|
| a. Black box (deterministic, unknown function) | rewrites that keep the calls: reuse `sin(x)` instead of computing it twice, move a call out of a loop, reorder code around it | hours | LLVM may compute `sin(constant)` at build time with its own math, so "same input, same output" can fail between a build-time and a runtime result. Cover only calls on runtime values. |
| b. Error-bounded spec (e.g. "`exp(x)` within 1 ulp of eˣ") | error bounds that pass through these calls | weeks | Verus has no sin or exp on `real`, so describe them by properties (bounds, monotonicity, identities). ulp bounds are documented only for some libraries (glibc yes, macOS no), so claims are per platform and tested against high precision, not proved. |
| c. Correctly rounded library (CORE-MATH) | the exact model, `exp(x) = rnd(eˣ)`, like `+` and `sqrt` | b, plus a dependency change | the crate must switch math libraries, which changes its results: the user has to accept that. |

Plan: a first (most real speedups), b only if a target needs error bounds through these calls.

### 4e. Fast-math — NOT DONE (probably not needed)

Rust has no global fast-math switch. It has the unstable `*_fast` intrinsics (undefined behaviour
if any input or result is NaN or infinite) and the newer "algebraic" float operations (the
compiler may reorder and fuse; check whether these are stable before relying on them). Their
result is "some rewrite of the expression", which is hard to model exactly.
- **Already covered another way:** under `--float-tolerance` the agent writes the reordering
  explicitly (several running totals, reassociation, `mul_add`), and Verus proves the bound for
  that exact code. That gives the same speed, and explicit multi-accumulator code vectorizes.
- **If a target already uses the `*_fast` intrinsics:** Verus can prove the inputs and results
  are always finite, so the undefined behaviour cannot happen. Bounding the value would need a
  "some reordering" spec.

---

## 5. Is there a paper here?

Prior work, found 2026-12-20:
- **[Agentic Verified Optimization of Real-World Software](https://arxiv.org/pdf/2610.30188)** (Oct 2026): an agent finds faster code plus an equivalence proof, in Lean, on real applications. This is our core idea in another proof assistant. **Read it first** and see what it does not cover.
- **[VERT](https://arxiv.org/pdf/2404.18852):** LLM output proved equivalent with Verus, for transpilation rather than speedups.
- **[CuVerFlo](https://arxiv.org/html/2612.29125)** (Dec 2026): a Verus-guided agent harness for Rust CUDA kernels, with spec-tamper and assumption checks.
- **[AutoVerus](https://dl.acm.org/doi/10.1145/3763174), [RAG-Verus](https://arxiv.org/pdf/2502.05344), [KVerus](https://arxiv.org/pdf/2605.03822):** LLMs writing Verus proofs, not optimizing.
- **Float error bounds:** [Daisy](https://people.mpi-sws.org/~eva/papers/tacas18_daisy_toolpaper.pdf), FPTaylor and [FloVer](https://arxiv.org/pdf/1707.02115) are mature tools. No LLM optimizer driving them turned up.

So "LLM finds a faster version and proves it equal" is not novel alone. What could be novel:
1. multi-function changes proved at a computed boundary (region mode, built);
2. private data-layout changes proved through a lossless view (built);
3. concurrent code via the same-atomic-trace contract (direction 1);
4. float rewrites with proved error bounds (direction 4b/4c).

Any two of these plus real results would make a plausible workshop paper.

**The bottleneck is evaluation, not features.** We need roughly 10 to 20 accepted, proved wins on real crates, plus failure cases, cost per run, and the proof scope of each. Today: one real win (`step_wave`) and one fixture run.

## Suggested order

1. Same atomic trace (1) + stress run (2) + determinism axiom (4a).
2. A batch of real-crate runs to build the evaluation.
3. Rounding-model library (4b) on small float kernels.
4. In parallel: propose `by (float)` (4c) to the Verus maintainers.
5. rust-analyzer index (3) when a run shows it's needed.
