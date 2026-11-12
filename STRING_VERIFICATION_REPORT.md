# String verification report: `examples/messy/access_log.rs`

Branch `string-verification`. All Kani numbers are from this machine (Apple Silicon, 24 GB RAM),
Kani 0.68.0 / CBMC 6.11, one Kani job at a time, each under a memory guard (4–6 GB cap).
"len" is the maximum string length in bytes the proof considers.

## 1. Summary

**What works end to end now**

- The pipeline accepts string code: `&str`, `&[&str]`, `&Struct` parameters (with `String` /
  `Option<String>` fields), `String` / `Vec<..>` / struct return types, and heap types inside
  bodies (`Vec`, `String`, `HashMap`, `BTreeMap`, ...). Workspace generation, guardrails,
  compile, property tests, benchmark and Kani all run on `access_log.rs`.
- **Property tests and benchmarks are realistic.** The string generators are seeded from
  `@example` lines in the reference and mutate them (token swaps, digit re-rolls, character
  edits, whitespace). Over 10,000 proptest inputs, `parse_line` returns `Ok` 31% of the time and
  each of the 5 error kinds 2–43%. Random ASCII alone would hit the `Ok` path essentially never.
- **Kani proves the two small functions:** `status_class` (all 65,536 `u16` values, 18 s,
  2.1 GB) and `is_error`. `is_error` needed a new idea, *compositional proof with a proved
  model*, which cut it from 62 s / 5.3 GB to 11 s / 1.4 GB (sanity).
- **The four string-heavy functions cannot be proved** (`parse_line`, `normalize_path`,
  `summarize`, `users_with_errors`). Even `normalize_path` on a **1-byte** input runs CBMC past
  4 GB. The pipeline now handles this honestly: when the reference's own proof times out or
  runs out of memory, that function becomes **"property-tested only"**. Accepted attempts say
  which functions were proved and which were only tested, and the run summary tags each function
  with `evidence: proved | tested_only | unchanged`.
- **Corpus case `corpus/access_log`:** a known-good fast version (3.3x–170x faster per function)
  plus two known-bad versions. One is a bug only Kani catches (`status_class` wrong only at
  status 1000; all 10,000 property tests pass). The other is a bug property tests catch
  (`normalize_path` treats empty segments as numbers).

**End-to-end results**

- `vlab corpus-test`: **all 24 rows pass** (varint, sort8, access_log, `_invalid`,
  `_bad_reference`). access_log rows: reference sanity proved (status_class 15.9 s, is_error
  9.9 s, others skipped as tested-only); known_good proved (22.4 s + 11.8 s solve); the
  status-1000 bug was caught by Kani (`status = 1000` → `":xx"`); the empty-segment bug was
  caught by property tests.
- Orchestrator, scripted proposer (`run access_log --proposer scripted --max-attempts 3
  --kani-timeout 120`, 532 s total): setup marks 4 functions tested-only (parse_line, summarize,
  users_with_errors: 120 s timeouts; normalize_path: memory cap at 28 s) and proves
  status_class / is_error. Attempt 1 was rejected by property tests, attempt 2 by a Kani
  counterexample, and attempt 3 was accepted with "proved equivalent within the bounds:
  `status_class`, `is_error`; changed but property-tested only (no proof): `parse_line`,
  `normalize_path`, `summarize`, `users_with_errors`". Final speedups: parse_line x5.3,
  normalize_path x5.9, status_class x3.3, is_error x173, summarize x6.2, users_with_errors x15.4.
- **One real LLM run** (`run access_log --proposer openai --max-attempts 4 --plateau 0
  --kani-timeout 120`, 1035 s, log `runs/20261112-032458-access_log-s73c.jsonl`, not
  committed). **4/4 attempts accepted**, 0 counterexamples. Final vs reference: parse_line
  x5.7, normalize_path x5.2, status_class x2.4 (proved), is_error x120 (proved), summarize
  x6.4, users_with_errors x213. The four non-scalar functions are labelled TESTED ONLY. The
  biggest wins (users_with_errors: an early return when `min_errors > lines.len()`, then one
  parse per line) are exactly in the tested-only area. As an extra check I re-ran the final
  code against the reference with **200,000 property-test cases per function: all pass.**
  That raises confidence, but it is not a proof.

**Bottom line:** today a messy, string-heavy module gets *proof* for its scalar logic and
*strong property testing* for its string logic, and the UI and summary label each one plainly.
Proving `Vec<String>` / `split` / `join` code with Kani at useful lengths is not practical on
this machine. The blowup is in CBMC's encoding of many small heap objects, not in solver choice.

## 2. Experiments

Times are wall-clock for the whole Kani run (compile + symex + solve). "OOM" means the memory
guard killed CBMC at the cap shown.

| # | Idea | Change | Harness / bounds | Result | Time | Peak mem | Notes |
|---|------|--------|------------------|--------|------|----------|-------|
| 1 | Baseline | none (std as is) | `normalize_path` sanity, len 4 | OOM | 408 s | >6 GB | 1.32M symex steps. Log dominated by `memchr` (std's word-at-a-time, 630 + 210 loop unwinds). |
| 2 | std model: `memchr` | stub `core::slice::memchr::{memchr,memrchr}` with byte loops | same, len 4, unwind 6 | timeout | 300 s | 5.0 GB | Symex 31 s (562K steps): the stub removed the memchr blowup, but SAT did not finish. |
| 3 | Solver: cvc5 (SMT) | `--solver cvc5` | as #2 | crash | 47 s | 1.6 GB | CBMC's SMT2 backend aborts ("map::at: key not found"). No z3/bitwuzla installed. |
| 4 | CBMC array flags | `--arrays-uf-always` / `--refine-arrays` | as #2 | OOM | 43 s / 41 s | 7.0 / 6.4 GB | Both worse. |
| 5 | Tight per-loop unwind | `--unwindset` (next_match:2, memchr:5) | as #2 | OOM | 36 s | 6.2 GB | 415K steps; fewer steps, same memory wall. |
| 6 | Smaller length | `normalize_path` len 2 / len 3 | unwind 4 | OOM | 27 s / 36 s | 6.2 / 6.4 GB | 291K steps at len 2. |
| 7 | Bisect (micro) | `split(c).count()`, len 4 | memchr stub | proved | 15.8 s | 1.5 GB | `split` alone is fine. |
| 8 | Bisect | `split` → `Vec<&str>` / `Vec<String>`, len 4 | memchr stub | proved | 23 s / 29 s | 1.8 / 2.1 GB | Allocation per segment costs ~0.3 GB. |
| 9 | Bisect | `split` → `Vec<String>` + per-char loop, len 2 | memchr stub | proved | 57 s | 5.2 GB | 3.1M vars / 13.1M clauses: already near the cap. |
| 10 | Bisect | `join` of ≤3 symbolic 1-byte `String`s | memchr stub | OOM | 19 s | >6 GB | **`join` over a symbolic-length `Vec<String>` is the wall.** |
| 11 | std model: `join` | stub `alloc::str::join_generic_copy` with a simple loop | as #10 | OOM | – | >6 GB | Did not help. |
| 12 | No memory-safety checks | `--no-memory-safety-checks` | as #10 | OOM | 13 s | >6 GB | Did not help: the cost is the heap encoding, not the checks. |
| 13 | Black-box allocator | stub `alloc::alloc::{alloc,dealloc,realloc,..}` with a bump/bucket model | as #10 | OOM | 17 s | >6 GB | Did not help. |
| 14 | Input shape | separators concrete, other bytes from {0,7,a,Z} | `normalize_path` len 4 | OOM | 43 s | >6 GB | 521K steps; no useful constant folding. |
| 15 | Byte-level fast version | hand-written byte parser (`fast.rs`) as the *candidate* | `parse_line` sanity, len 16, unwind 18 | timeout | 300 s | 3.2 GB | Still in symex at 300 s. Realistic lines are ≥ 30 bytes. |
| 16 | HashMap seeding | `HashMap::new()` under Kani | `summarize` | error | – | – | `RandomState` → `hashmap_random_keys` → unsupported `fill_bytes`. Would need a stub of `std::sys::random::hashmap_random_keys`. Not pursued, since `summarize` already fails on #10. |
| 17 | Generator quality | example-seeded mutating generators | 10,000 proptest inputs | works | 0.3 s | – | `parse_line` outcomes: Ok 31%, WrongFieldCount 43%, BadStatus 14%, BadMethod 7%, BadLatency 4%, BadUser 2%. Bench inputs: Ok 42%. |
| 18 | Scalar function | none | `status_class` sanity (all `u16`) | proved | 17.8 s | 2.1 GB | `to_string` + `format!` are fine on a scalar. |
| 19 | Two `format!` calls | none | `is_error` sanity, 4 string fields len 1 | proved | 62 s | 5.3 GB | OOM at a 4 GB cap (11 s). Equivalence would exceed 6 GB. |
| 20 | **Compositional proof** | `@model_of status_class` on a private `status_class_model`; lemma proves model == `status_class` for every `u16`; callers' harnesses stub the reference's `status_class` with the model | `lemma_status_class` | proved | 20–24 s | 1.8–2.0 GB | Run once per workspace, cached. |
| 21 | Compositional proof | as #20 | `is_error` sanity | proved | 7.5–11 s | 0.7–1.4 GB | **5x faster, 4x less memory than #19.** |
| 22 | Compositional proof | as #20 | `is_error` equivalence vs a naive copy (candidate still calls its own `status_class` twice) | proved | 52 s | 3.8 GB | A real fast candidate (no `format!`) is far cheaper. |
| 23 | Through vlab | `vlab verify --sanity` | `normalize_path`, len 3 | OOM | 27 s | 4.5 GB (cap 4 GB) | |
| 24 | Smallest input | hand-edited harness | `normalize_path`, len ≤ 1, then exactly 1 | OOM | 15 s / 14 s | >4 GB | Only 192K steps / 3,051 VCCs, yet >4 GB in propositional reduction. |
| 25 | Through vlab | `vlab verify --sanity` | `parse_line`, len 8 | timeout | 300 s (+ a wasted kissat retry) | ~2.5 GB | Still in symbolic execution at 300 s (two-way string searcher from `replace`/`ends_with`). Led to the change: no solver fallback when symex never finished. |
| 26 | Through vlab | `vlab verify --sanity` | `summarize`, 1 line of len ≤ 8 | not measured | – | – | Stopped by hand. It calls `parse_line` (#25) and `normalize_path` (#24), so it cannot be cheaper. |
| 28 | Corpus: known_good equivalence | `corpus/access_log/known_good/fast.rs` | `equiv_status_class`, `equiv_is_error` (with lemma) | proved | 22.4 s / 11.8 s solve | ≤ 2.1 GB | Other four functions: property tests only (`tested_only`). |
| 29 | Corpus: Kani-only bug | `known_bad/status_class_1000.rs` (wrong only at status 1000) | `equiv_status_class` | **counterexample** | 22.7 s | 1.9 GB | Kani: `status = 1000`, expected `"1xx"`, got `":xx"`. All 10,000 property tests passed this candidate. |
| 30 | Corpus: test-caught bug | `known_bad/empty_segment.rs` | proptest | caught | 1.0 s | – | `normalize_path("/api/6items/12/price")` differs. |
| 27 | Memory-kill guard | `scripts/kani-guard.py`, `proc.rs` RSS cap | several | works | – | – | Killed CBMC at the cap every time (2 GB, 4 GB, 6 GB tests). No stray processes after any run; SIGTERM to vlab mid-proof leaves no `cbmc`. Polling every 1 s (RSS grew ~0.5 GB/s). |

## 3. Pipeline changes

**Process safety** (`scripts/kani-guard.py`, `rust/vlab/src/proc.rs`)
- Every child runs in its own process group. On timeout the whole tree is killed (group plus
  descendants that changed group) and swept again after exit.
- Memory guard: the process tree's RSS is polled every 1 s. It is killed above `VLAB_RSS_CAP_MB`
  (default 6144) or when system free memory drops below `VLAB_MIN_FREE_PCT` (default 10). The
  result says `outOfMemory` plus `peakRssMb`, and a memory kill skips the solver fallback (a
  different SAT solver cannot help a symex blowup).
- vlab handles SIGINT/TERM/HUP by killing the running child group.

**Contract** (`rust/vlab/src/contract.rs`, `model.rs`)
- New parameter kinds: `&str` (needs `/// @bound p N`), `&[&str]` (`/// @bound p L E`: at most
  L strings of at most E bytes), and `&Struct` (String fields default to 4 bytes; override with
  `@bound p.field N`). Returns may be `String`, `Vec<..>` or local structs.
- Heap types are allowed inside bodies. **This is a deliberate relaxation of SPEC v1**, where
  they were a non-goal. Still banned: `Rc`, `Arc`, `LinkedList`, owned `Vec`/`String`
  parameters, and everything previously banned. All `_invalid` corpus cases are still rejected.
- New annotations: `@example <param> "<literal>"` (generator seeds), `@solver <name>`, and
  `@model_of <pub fn>` on a private fn (see below).
- Each entry carries plain-language `assumptions` (ASCII, length bounds, models used), shown in
  verification results.

**Compositional proof with proved models** (new)
- A private fn annotated `/// @model_of f` must have exactly `f`'s signature, and `f`'s
  parameters must all be plain integers/bool/char with no `@requires`. That way the lemma covers
  every possible call and the substitution is sound.
- `vlab gen` emits `lemma_f` (asserting `reference::f(x) == reference::model(x)` for all x). For
  every entry that reaches `f` (call graph over the paste), it also adds
  `#[kani::stub(crate::reference::f, crate::reference::model)]` to that entry's harnesses.
- `vlab verify` proves the lemma first (cached in `logs/lemmas.json`, cleared by `vlab gen`). If
  the lemma fails, the dependent proof is not attempted.

**Kani harness generation** (`gen/kani.rs`, template `core/kani/models.rs`)
- Symbolic ASCII strings (`vlab_str`: N symbolic bytes + symbolic length, each byte < 128) and
  structs (`vlab_any_<Struct>`).
- std models: `memchr`/`memrchr` replaced by byte loops on *both* sides of the miter.
  `vlab_models` (runner bin) differential-tests the models against std.
- `-Z stubbing` is always on. Harnesses whose candidate is token-identical to the reference are
  `proved` without Kani (`identical: true`).

**Tests and bench** (`gen/runner.rs`, template `runner/src/lib.rs`)
- String strategies seeded from `@example`s with mutations plus random ASCII. Struct
  strategies/generators. `Feed` encodes counterexample bytes in the same order as the harness,
  so Kani counterexamples replay in Rust.

**Orchestrator and UI** (`orchestrator/src/run.ts`, `shared/events.ts`, `web/.../panels.tsx`)
- A reference sanity proof that times out / runs out of memory marks the function `tested_only`
  instead of failing setup. A counterexample, vacuous proof or error in the reference still
  stops the run.
- Attempts skip Kani for tested-only functions (verdict `skipped`, shown as "NOT PROVED:
  property-tested only"). The accept reason lists which functions were proved and which were
  only tested. `RunSummaryFn.evidence` is `proved | tested_only | unchanged`; the CLI's final
  table and the web run summary print "TESTED ONLY (no proof)" / "tested only" for those rows.
- vlab no longer retries other SAT solvers when a timeout happened before symbolic execution
  finished (the solver never ran), nor after a memory kill.

**Corpus**: `corpus/access_log/` (reference with annotations and model; `known_good/fast.rs`;
`known_bad/status_class_1000.rs`, `known_bad/empty_segment.rs`; `meta.toml` with
`tested_only = [...]`, which `vlab corpus-test` honours the same way the orchestrator does).

**Commands**
```sh
cd rust/vlab && cargo build --release
V=rust/vlab/target/release/vlab
$V check  --paste corpus/access_log/reference.rs
$V gen    --paste corpus/access_log/reference.rs --out work/al
$V guard  --ws work/al --candidate corpus/access_log/known_good/fast.rs
$V build  --ws work/al && $V test --ws work/al && $V bench --ws work/al
VLAB_RSS_CAP_MB=4096 $V verify --ws work/al --fn is_error --sanity --timeout 300
VLAB_RSS_CAP_MB=4096 $V verify --ws work/al --fn status_class --timeout 300
$V corpus-test --corpus corpus --work work/corpus
# orchestrator, scripted proposer:
cd orchestrator && npx tsx src/cli.ts run access_log --proposer scripted
```

## 4. Trust and soundness notes

- **"Proved" for strings means proved for ASCII inputs up to the stated length.** Non-ASCII
  input and longer strings are covered only by property tests. Each result lists its
  assumptions.
- **std models are trusted code.** The `memchr`/`memrchr` stubs replace std on both sides, so
  a bug in std's memchr would be invisible, and a wrong model could hide a real difference. They
  are tiny and differential-tested (`vlab_models`), but not proved.
- **Proof models are not trusted; they are proved.** `@model_of` substitution is backed by a
  Kani lemma over the target's *entire* input domain, and only scalar-parameter targets are
  allowed, so no caller can pass an input outside the lemma. The model is substituted only
  inside the reference. The candidate is always verified as written.
- **"Tested only" is weaker evidence.** Run summaries and accept messages say so per function.
  Property tests (10,000 cases, example-seeded) caught the empty-segment bug at once, but missed
  the status-1000 bug in every run. Kani found it. That gap is exactly what tested-only
  functions give up.
- **Identical-code shortcut:** a function whose reachable code is token-identical to the
  reference is marked proved without Kani. That is sound only because both sides compile the
  same tokens against the same frozen types.
- **Corpus relaxation:** `meta.toml tested_only` lets corpus-test skip proofs known to be out
  of reach. It is explicit per case and does not affect other cases.
- **Machine safety:** swap grew to ~11 GB during earlier 6 GB runs. Most later runs used a 4 GB
  cap.

## 5. Next steps

1. **Different proof strategy for string code:** prove the *candidate* against a
   *specification* written over byte slices (no `Vec<String>`), and separately prove the spec
   against the reference for very short inputs. Or use a tool with a better heap model for this
   style of code (e.g. a Rust-to-SMT translation with sequence theory).
2. **Per-length harnesses with concrete lengths plus `split` models** (`str::split` and
   `join` modelled on index ranges instead of heap `String`s). #11 suggests a `join` model
   alone is not enough. The model would have to avoid allocating per segment.
3. **Compositional stubs on the candidate side:** once `equiv_f` is proved for the current
   candidate, its `f` could also be replaced by the model in callers' harnesses (sound by
   transitivity). That would make `is_error`-style callers cheap even for naive candidates.
4. **HashMap support:** stub `std::sys::random::hashmap_random_keys` with a constant so
   `HashMap::new()` works under Kani (equal keys on both sides; iteration order is then
   deterministic but still differs from a sorted order, which the miter would catch).
5. **Bigger generators budget:** for tested-only functions, raise proptest cases or add
   coverage-guided fuzzing (cargo-fuzz differential harness) to narrow the evidence gap.
