# Future directions

Written 2026-12-20, updated 2026-12-22. These are ideas, not commitments. Each one says what it is, what it would cost, and what it unlocks.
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
`spike/float_model/README.md`. Who picks the bound: `--bound-agent` runs an independent agent
after the optimizing agent, on the original code of exactly the changed functions, and freezes its
contracts; `--float-bound-file` lets a human fix them in advance. 4c (a `by (float)` mode in Verus) is still open; one small vstd gap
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

So "LLM finds a faster version and proves it equal" is not novel alone. What could be novel
(all four are built, as of 2026-12-21):
1. multi-function changes proved at a computed boundary (region mode);
2. private data-layout changes proved through a lossless view;
3. concurrent code via the same-atomic-trace contract (direction 1);
4. float rewrites with proved error bounds (direction 4), with the bound chosen by an independent
   agent that never sees the optimized code.

Any two of these plus real results would make a plausible workshop paper.

**The bottleneck is evaluation, not features.** We need roughly 10 to 20 accepted, proved wins on real crates, plus failure cases, cost per run, and the proof scope of each. Today: two small real wins from single-function mode (`step_wave` ×1.14, `region_offset` ×1.31) and fixture runs of region mode, atomics and floats.

## 6. SIMD — NOT DONE

Explicit SIMD (`std::arch` intrinsics, `std::simd`) is often the largest single speedup in numeric
code. Verus knows nothing about it.
- **Idea:** a lane-by-lane model library, built like the float model. Each intrinsic becomes "apply
  this scalar operation to each lane", using the integer semantics or the IEEE model per lane.
  It's trusted like the float model and validated against the hardware the same way (random
  inputs, compare bits).
- **Cost:** medium. There are hundreds of intrinsics, so start with the 20 or so a target uses
  (loads and stores, add, mul, fma, min/max, compare, shuffle, horizontal sum). Each platform
  (x86 SSE/AVX, arm NEON) has its own set; `std::simd` is portable but unstable.
- **Interaction with floats:** a SIMD sum is a reordered sum, so it needs an error-bound contract.
  That path already exists.
- **Unlocks:** vectorized loops in DSP, distance functions and hashing.

## 7. `unsafe` tricks — NOT DONE

Common speedups: `get_unchecked` (removing bounds checks), raw pointer loops,
`ptr::copy_nonoverlapping`, `MaybeUninit` buffers (`MaybeUninit` already works).
- **Idea:** give `get_unchecked` and friends a trusted spec whose precondition is "index in
  bounds". The agent must then prove every access is in bounds, which Verus does well. That's
  stronger than the original's runtime check and costs nothing at runtime.
- **Raw pointers:** Verus has its own pointer model (`vstd::raw_ptr`, permissions). Code
  written against plain Rust pointers would need a trusted bridge. Larger and riskier; only if a
  target needs it.
- **Cost:** small for `get_unchecked` (a few reviewed specs); large for general pointer code.

## 8. Parallelism (threads, rayon) — NOT DONE

Today the agent can't make code parallel: the atomic-trace model only allows keeping the same
atomic operations.
- **Idea, for pure computations:** a new contract shape, "split, compute, combine". The candidate
  splits the input into chunks, processes them (sequentially in the proof), and combines the
  results. Verus proves the combination equals the sequential answer: exactly for integer sums
  and other associative operations, within an error bound for floats. A trusted spec for
  `rayon::join` / `par_iter` says it computes the same thing as running the chunks in order.
- **Soundness:** this only holds if the chunks don't share mutable state. Pure functions on
  slices make that checkable (`&[T]` in, owned results out).
- **Cost:** medium to large: the trusted rayon/`thread::scope` specs, a contract template, and a
  benchmark that measures wall time on several cores.
- **Unlocks:** multi-core speedups, the most visible kind of win.

## 9. Locks and channels — NOT DONE

`Mutex`, `RwLock`, `Condvar` and mpsc channels are more common in real code than raw atomics.
- **Idea:** extend the atomic trace with lock events: `lock(m)`, `unlock(m)`, `send(c, v)`,
  `recv(c)` (an unknown value, like an atomic load). Same rule as atomics: the candidate performs
  the same synchronization operations in the same order, and everything between them may change.
  That covers "do less work while holding the lock", but not lock splitting or lock-free rewrites.
- **Cost:** medium. It reuses the trace machinery; the wrapper specs and the shim pattern need lock
  guards (RAII), which is the fiddly part.

## 10. Rust that Verus still can't handle — NOT DONE (smaller than it looks)

Checked 2026-12-16 (`spike/verus_support/`): iterator chains (`zip`, `map`, `fold`, `filter`,
`chunks`, `sum`, `collect`), closures, trait generics, `dyn Trait` calls, `String` basics,
`HashMap` and `MaybeUninit` all prove. What does not:
- **Missing in vstd:** `windows`, `chunks_exact`, `step_by`, integer `pow`, `/` by `NonZero`
  (upstream PR drafted), printing and formatting. Each is a candidate for a reviewed std spec
  (like `rem_euclid`) or an upstream vstd PR. They are small, but each one is trusted.
- **Not tested yet:** async code, raw pointer arithmetic, `std::arch` (direction 6),
  `thread::spawn` and locks (directions 8 and 9), procedural-macro-heavy code, deep generic
  code with associated types (e.g. `nalgebra`-style).
- **Plan:** re-run the spike for each new construct a real target hits, and add specs as needed.
  Don't build ahead of a target.

## 11. Candidate targets (suggested 2026-12-22, not yet surveyed)

Already tried in single-function mode (2026-12-16): rust-dos, wie, Firewheel, opool, qdrant.
Six of ten packages had nothing Verus could handle then, mostly because of floats and atomics,
**which are now supported**, so re-surveying them in region mode is the cheapest next step.

New candidates (fit to confirm with a survey run; look for pure-Rust hot loops, benches, an
active maintainer):

| Area | Crates | Why they might fit |
|---|---|---|
| Audio DSP (floats) | `biquad`, `dasp`, `fundsp`, `rubato` | small float kernels (filters, resampling), clear "within error bound" contracts |
| 2D geometry (floats) | `kurbo`, `lyon_geom`, `geo` | curve and polygon math, many small pure functions |
| Statistics and ML (floats) | `statrs`, `smartcore`, `linfa` | sums, dot products, distances; reordering wins with error bounds |
| Vector search (floats, an AI library) | `instant-distance`, `hnsw_rs` | distance functions are the hot path; multi-accumulator rewrites |
| Checksums and hashing (integers) | `adler2`, `crc32fast` (scalar path), `fnv`, `twox-hash`, `xxhash-rust` | bit-exact integer code, a classic fit for Verus |
| Encoding (integers) | `integer-encoding` (varint), `base64`, `hex`, `half` (f16 conversion) | byte loops; `half` is bit manipulation on floats |
| Concurrency (atomics) | `concurrent-queue`, `crossbeam-utils` (`Backoff`, `AtomicCell`), `arc-swap` | tests the atomic-trace model on real lock-free code |

Poor targets: crates already tuned by experts (`memchr`, `ryu`, `simd-json`, `rustfft`) are hard
to beat, and gains there would be implausible.

## Suggested order (updated 2026-12-22)

Done: same atomic trace (1), stress runs (2), floats (4a, 4b, f32, frozen bounds).
1. **A batch of real-crate runs** (11): re-survey the blocked crates first, then new ones. This
   builds the evaluation and shows which of 6–10 real code actually needs.
2. **Red-team the checker:** an agent told to get a wrong optimization accepted, plus known attack
   patterns kept as regression tests (one was found by hand: a local `fn U()` shadowing the float
   model's).
3. Whichever of SIMD (6), `get_unchecked` (7) or parallelism (8) the runs ask for.
4. Library math functions (4d), locks and channels (9), rust-analyzer (3) when a target needs them.
5. In parallel: upstream PRs (vstd NonZero division, float negation) and the `by (float)`
   proposal (4c).
