# SPEC: Verified LLM Optimizer (Rust + Kani demo)

> Audience: a coding agent building this project from scratch.
> Status: plan, as of 2026-11-10. Nothing here is implemented yet.
> Items marked **VERIFY** depend on tool details that may have changed; check them against current docs before relying on them.

## 1. What we are building

A web app where a user pastes a Rust function or small module that satisfies the **input contract** (section 3) and presses **Run**. The system then loops:

1. An LLM proposes a faster version of the module.
2. Cheap gates screen it: guardrails, compile, property tests, benchmark.
3. Kani tries to prove the candidate equivalent to the original for every allowed input.
4. A candidate is accepted only if it is **both proved and faster**. Every failure is fed back to the LLM.

A React UI streams every step live: the LLM's reasoning, the code diff, property-test and benchmark results, the Kani verdict or counterexample, and the decision that follows.

**Priorities:** it must work end to end on *any* input that satisfies the contract, with no hand-written per-input code, and it must look good. Speed is not a goal: runs may take minutes, and the Kani timeout defaults to 10 minutes per harness.

**Default example:** the protobuf varint codec (`encoded_len`, `encode`, `decode`, `zigzag_encode`, `zigzag_decode`) is preloaded in the paste box. It is one corpus entry (section 9), not a special case in the code.

**Non-goals for v1:** floats, heap types, SIMD, `unsafe`, unbounded proofs, multi-file input.

## 2. Architecture

```mermaid
flowchart LR
  UI["React UI<br/>paste box + Run, attempt cards, panels"]
  ORCH["Orchestrator (Node/TS)<br/>contract check + codegen<br/>LLM loop, stage runner<br/>event log (JSONL)"]
  LLM["LLM API<br/>structured JSON proposals"]
  subgraph SB["Sandbox: generated Rust workspace in Docker, no network"]
    G["1. Guard + build<br/>syn rules, cargo build"]
    P["2. Property tests<br/>proptest ref vs candidate"]
    B["3. Benchmark<br/>criterion, generated inputs"]
    K["4. Kani proof<br/>generated miter harness per pub fn"]
  end
  UI -- "paste + run" --> ORCH
  ORCH -- "SSE events" --> UI
  ORCH -- prompt --> LLM
  LLM -- proposal --> ORCH
  ORCH <-- "runs stages, reads JSON results" --> SB
```

- There are three processes: the React UI, a Node/TypeScript orchestrator, and a sandboxed Rust workspace. The orchestrator generates the workspace from each paste and drives it through a CLI called `vlab`.
- The orchestrator is the only component that talks to the UI, the LLM and the sandbox.
- The orchestrator is written in TypeScript so the event types (section 7) can be shared with the frontend. All Rust tooling runs as subprocesses.
- **The harness generator is deterministic code, not the LLM.** It reads `pub fn` signatures and annotations and writes property tests, benchmark inputs and Kani harnesses from fixed templates.

### Repo layout

```text
verified-optimizer/
  rust/
    vlab/               CLI: check | gen | guard | test | bench | verify | corpus-test (all print JSON)
      src/contract.rs   syn-based contract checker for pastes
      src/gen/          templates: types.rs split, proptest, criterion, Kani harnesses
    template/           skeleton crate the generator fills per run
  corpus/               test cases (section 9)
  orchestrator/         TypeScript: run loop, prompts, SSE server, JSONL logs
  web/                  Vite + React UI
  runs/                 JSONL logs of past runs (replayable)
```

For each run, `vlab gen` writes a fresh workspace containing:

- `types.rs`: the frozen types.
- `reference.rs`.
- `candidate.rs`: overwritten on each attempt.
- Generated `tests/`, `benches/` and `kani/` files.

## 3. Input contract

Any paste that satisfies this contract must run end to end. The contract exists so that harnesses, property tests and benchmarks can all be generated mechanically from function signatures. A paste that violates it is rejected **before the LLM is called**, and the UI shows the exact rule and line.

### 3.1 What the user pastes

The user pastes one Rust source file of at most 300 lines, containing:

- One or more `pub fn` entry points, up to 8. These are the functions that must stay equivalent.
- Any private helper functions, `const`s, and `struct`/`enum` definitions they use.
- Annotations in doc comments directly above each `pub fn`.

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError { Truncated, TooLong, Overflow }

/// @bound buf 11
/// @unwind 12
pub fn decode(buf: &[u8]) -> Result<(u64, usize), DecodeError> { /* ... */ }

/// @requires shift < 64
pub fn rotl(x: u64, shift: u32) -> u64 { /* ... */ }
```

### 3.2 Annotations

| Annotation | Required? | Meaning |
| --- | --- | --- |
| `@bound <param> <N>` | Yes, for every slice parameter | The slice's length ranges over `0..=N` in proofs and tests. N ≤ 64. |
| `@requires <bool expr>` | No | A precondition over the parameters. Inputs that fail it are excluded from proofs, tests and benchmarks. Multiple lines are ANDed. |
| `@unwind <N>` | No | The loop bound for Kani. Default: the largest `@bound` + 2, or 66 if the function has no slices (enough for a loop over 64 bits). |
| `@bench <name> <rust expr>` | No | An extra named benchmark input. |

### 3.3 Allowed types

| Where | Allowed | Not allowed (v1) |
| --- | --- | --- |
| Parameters | `bool`, `u8`–`u64`, `i8`–`i64`, `usize`, `isize`, `u128`/`i128` (slow to prove); `[T; N]` with N ≤ 64; `&[T]` and `&mut [T]` with `@bound`; `&mut [T; N]`; tuples of these | Floats, `Vec`, `String`, `Box`, maps, generics, trait objects, closures, `char` |
| Return values | Any allowed parameter type (owned), `()`, `Option<T>`, `Result<T, E>`, and structs/enums defined in the paste that derive `Clone, Debug, PartialEq, Eq` | Anything heap-allocated, references |
| Function bodies | Integer and bit operations, loops, `match`, slices, private helpers, `core` methods (`leading_zeros`, `wrapping_add`, …) | `unsafe`, `std::arch`/SIMD, I/O, `static mut`, `Cell`/`RefCell`, external crates, recursion, `async` |

### 3.4 Behavior rules

- **Pure:** the output depends only on the inputs.
- **Panic-free:** for every input allowed by `@bound` and `@requires`, the reference must not panic, overflow, or index out of bounds. Use `wrapping_*`/`checked_*` where wrapping is intended.
- **Bounded loops:** every loop finishes within `@unwind` iterations.

These rules are **checked, not trusted.** Before any LLM call, Kani runs once on the reference alone (the reference sanity harness, section 5.3). If that run finds a panic, an overflow or a loop that exceeds the bound, the run stops and the UI shows the counterexample as an error in the reference.

### 3.5 Definition of "equivalent"

For each `pub fn`, over all inputs allowed by `@bound` and `@requires`:

- The return values are equal (`==`).
- Every `&mut` parameter has equal contents after the call.
- The candidate does not panic, overflow, or exceed the loop bound.

### 3.6 What the LLM may change

The LLM may change function bodies, private helpers (including adding or removing them) and private `const`s.

The following are **frozen**:

- `pub fn` signatures.
- Every type that appears in a signature. These types move into a shared `types.rs` that both versions import, so results are directly comparable.

## 4. The optimization loop

Before the first attempt, a setup step runs once: contract check, workspace generation, and the reference sanity proof.

Each attempt runs the cheap, predictable checks first and stops at the first failure:

```mermaid
flowchart TD
  S1["1. LLM proposes a version"] -->|valid JSON| S2["2. Static guardrails (syn)"]
  S2 -->|pass| S3["3. Compile"]
  S3 -->|pass| S4["4. Property tests (proptest)"]
  S4 -->|outputs match| S5["5. Benchmark vs current best"]
  S5 -->|at least 5% faster| S6["6. Kani equivalence proof"]
  S6 -->|proved| ACC["Accept as new best"]
  S2 -->|rule broken| FB["Feedback to LLM<br/>failed stage + reason<br/>concrete input, expected vs got<br/>full attempt history"]
  S3 -->|compiler error| FB
  S4 -->|an input that differs| FB
  S5 -->|not faster| FB
  S6 -->|counterexample or timeout| FB
  FB -->|retry with feedback| S1
  ACC -->|next attempt must beat this| S1
```

**Stop rule:** the run stops after 6 attempts, or when 2 accepted attempts in a row each gain less than 5%.

### Gate details

- **Property tests** are property-based testing (PBT) with a single property, `reference(x) == candidate(x)` (differential testing). The generator builds `proptest` strategies from each signature:
  - Integers are biased toward 0, 1, max, min and powers of two.
  - Slice lengths range from 0 to `@bound`, and the edge lengths are always included.
  - Inputs are filtered by `@requires`.

  Run about 10,000 cases. A failure is a free counterexample, but passing is **never** treated as proof.
- **The benchmark runs before the proof.** Its cost is fairly predictable (an estimated 10–30 s, to be measured in phase 0). Kani can take seconds or many minutes, and there is no point proving a version that would be rejected for being slow. A wrong-but-fast candidate still reaches Kani.
  - The benchmark compares against the **current best**, not the reference.
  - Default inputs: a fixed-seed batch of 1,024 random valid inputs, plus any `@bench` inputs.
  - With several `pub fn`s, each is benchmarked separately. An attempt counts as faster if no function regresses by more than 2% and at least one improves by at least 5%.
- **Kani outcomes:** `proved` → accept. `counterexample` or `timeout` → retry, with the result as feedback. A timeout is shown as its own state, never as a pass.

## 5. Kani harness generation

`vlab gen` writes one miter harness per `pub fn` from a fixed template, using only the signature and the annotations. **The LLM never sees or edits harnesses**; it only replaces `candidate.rs`.

### 5.1 Parameter type → symbolic input

| Parameter type | Generated code |
| --- | --- |
| Integer or `bool` | `let a: u64 = kani::any();` |
| `[T; N]` | `let a: [T; N] = kani::any();` |
| `&[T]` with `@bound a N` | `let a_buf: [T; N] = kani::any(); let a_len: usize = kani::any(); kani::assume(a_len <= N); let a = &a_buf[..a_len];` |
| `&mut [T]` or `&mut [T; N]` | Build one symbolic buffer as above, copy it into `a_ref` and `a_cand`, pass one copy to each version, then assert the two buffers are equal |
| Tuple | One symbolic value per field |
| `@requires` | `kani::assume(<expr>);` after all inputs are built |

### 5.2 Example: generated harness for `decode`

```rust
#[kani::proof]
#[kani::unwind(12)]
#[kani::solver(cadical)]
fn equiv_decode() {
    let buf_buf: [u8; 11] = kani::any();
    let buf_len: usize = kani::any();
    kani::assume(buf_len <= 11);
    let buf = &buf_buf[..buf_len];
    assert_eq!(reference::decode(buf), candidate::decode(buf));
}
```

### 5.3 Reference sanity harness

This harness builds the same inputs but calls only `reference::f`. It runs once per paste, before any LLM call, to prove the reference itself is panic-free and loop-bounded. After that, any failure is always the candidate's fault.

### 5.4 Rules

- Keep Kani's built-in checks on. Overflow, out-of-bounds access and panics in the candidate are failures even when the outputs would match.
- Keep unwinding assertions on. A loop that runs past `@unwind` is a failure, not a silent pass.
- Add a `kani::cover!` reachability check to every harness, so a `@requires` that excludes every input cannot produce a vacuous "proof". **VERIFY** the exact macro usage.
- Run one harness per Kani process, with a wall-clock timeout (default 10 minutes).
- Run `cargo kani --harness <name>` and parse each check's property, status and source line, plus the verification time and the solver.

### 5.5 Counterexample extraction

1. Use Kani concrete playback (`--concrete-playback=print`) to get the failing input as a generated unit test. **VERIFY** the flag names for the installed Kani version; some features have been unstable.
2. Run that input through both versions in plain Rust to capture both outputs.
3. Give the UI and the LLM `input`, `expected`, `got` and the failed property.

### 5.6 Solvers

Start with CaDiCaL. On a timeout, retry the same harness with `kissat` or `minisat` before giving up. Non-constant multiplication, division and `u128` are the usual causes of slow proofs, so the UI should say so when a timeout happens on such code.

## 6. LLM design

The LLM returns structured JSON every turn, so the UI can show its reasoning as labelled parts. If the API offers streamed thinking, stream it into the UI as well. The structured fields are what the rest of the system relies on.

### 6.1 Response schema (one per attempt)

```json
{
  "observation": "What is slow in the current version and why",
  "strategy": "The one idea this attempt tries",
  "changes": ["Replace per-byte loop with one 8-byte load", "..."],
  "edge_cases_considered": ["len < 8", "10th byte overflow", "overlong zeros"],
  "response_to_feedback": "How this attempt addresses the last counterexample (empty on first try)",
  "confidence": "low | medium | high",
  "code": "<the whole replacement module>"
}
```

When Kani finds a counterexample whose input class is missing from `edge_cases_considered`, the UI should point out that gap.

### 6.2 Prompt context each turn

- The pasted reference module, its annotations, and the equivalence rules (section 3.5). The LLM returns a whole replacement module, not a single function.
- The current best verified version and its benchmark numbers.
- Every earlier attempt in the run: strategy, verdict, and for failures the counterexample (`input`, `expected`, `got`, failed property).
- The guardrail rules below, stated plainly.

### 6.3 Guardrails

Guardrails are enforced in code before compiling. Parse the candidate with `syn` and reject it on any hit:

- The set of `pub fn`s differs, or any signature changed; a new `pub` item appears; a frozen type is redefined instead of being imported from `types.rs`.
- `unsafe`, `std::arch`, SIMD intrinsics, or new crates.
- Calls into `reference::`. Without this rule the model could "optimize" by calling the original, which makes the proof trivially true.
- `cfg!(kani)`, `#[cfg(kani)]` or `#[cfg(test)]`. Without this rule the candidate could behave differently under verification.
- Any violation of the contract's body rules (recursion, `static mut`, I/O, external crates), or more than 300 lines.

### 6.4 Budget

At most 6 attempts per run (see the stop rule in section 4). Use a temperature around 0.7 so retries explore, and send the full attempt history so the model does not repeat a failed idea.

## 7. Event model

The orchestrator emits one append-only stream of typed events over Server-Sent Events. The frontend is a pure function of this stream. The same events are written to `runs/<runId>.jsonl`, which makes every run replayable.

```ts
type Stage = "llm" | "guard" | "compile" | "proptest" | "bench" | "kani";

type EntrySpec = {
  name: string; signature: string;
  bounds: Record<string, number>; requires: string[]; unwind: number;
};

type Event =
  | { t: "run_started"; runId: string; source: string; corpusId?: string }
  | { t: "contract_result"; ok: boolean; entries: EntrySpec[]; violations: { rule: string; line: number; msg: string }[] }
  | { t: "setup_result"; ok: boolean; refSanity: KaniDetail[] }        // Kani on the reference alone
  | { t: "attempt_started"; attempt: number }
  | { t: "llm_thinking_delta"; attempt: number; text: string }          // streamed
  | { t: "llm_proposal"; attempt: number; proposal: Proposal; diff: string }
  | { t: "stage_started"; attempt: number; stage: Stage; fn?: string }
  | { t: "stage_log"; attempt: number; stage: Stage; line: string }      // raw tool output
  | { t: "stage_result"; attempt: number; stage: Stage; fn?: string; ok: boolean; ms: number; detail: StageDetail }
  | { t: "decision"; attempt: number; action: "accept" | "retry" | "reject_slower" | "give_up"; reason: string }
  | { t: "run_finished"; summary: RunSummary };

type KaniDetail = {
  harness: string;
  verdict: "proved" | "counterexample" | "timeout" | "error";
  checks: { property: string; status: "SUCCESS" | "FAILURE" | "UNREACHABLE"; line?: number }[];
  solver: string; solveMs: number;
  counterexample?: { input: string; expected: string; got: string; failedProperty: string };
};

type BenchDetail = { perFn: { fn: string; refNs: number; bestNs: number; candNs: number; ciPct: number }[] };
```

- `Proposal` is the schema from section 6.1.
- `StageDetail` is a union of `KaniDetail`, `BenchDetail`, and simpler shapes for guard, compile and proptest results.
- `RunSummary` holds per-function reference time, final time, speedup, attempt count, counterexamples caught and proof time.

## 8. Frontend

**Stack:** Vite, React, TypeScript, Tailwind, `@monaco-editor/react` (for both the editor and diffs), and a `useReducer` that folds events into state.

### 8.1 Screens and regions

- **Input screen (before a run):**
  - A Monaco editor for the paste, a "Load example" dropdown fed from the corpus, and a live contract check (debounced call to `vlab check`).
  - Each detected `pub fn` appears as a card showing its signature, bounds, preconditions and unwind value.
  - Violations appear as editor squiggles labelled with the rule name.
  - **Run** stays disabled until the paste is valid.
- **Setup strip (top of a run):** contract check, workspace generation and the reference sanity proof, each with a status. If any of them fails, the run stops and the reference's own counterexample is shown.
- **Left rail:** the `pub fn`s, each with a status (waiting, proved, regressed) and its current best speedup.
- **Center:** the attempt timeline. Each attempt (which rewrites the whole module) gets a card. New cards slide in at the bottom and the view auto-scrolls while the run is live.
- **Top bar:** Run, Stop, replay of a saved run, and the LLM model and Kani versions.

### 8.2 Attempt card, top to bottom

1. **Header:** the attempt number, the one-line `strategy`, the LLM's confidence, and the verdict badge once it is known.
2. **Reasoning:** `observation`, the `changes` list, and `edge_cases_considered` as chips. For attempts after a failure, show `response_to_feedback` first, linked to the counterexample it answers. Put the streamed thinking in a collapsible panel.
3. **Diff:** a Monaco side-by-side diff with a toggle between "vs reference" and "vs previous attempt".
4. **Pipeline stepper:** guardrails, compile, property tests, benchmark, Kani, with one row per `pub fn` for the last three.
   - Each step shows a spinner, then pass or fail with its time.
   - Clicking a step expands its raw log.
5. **Kani panel:** the harness, solver, solve time, and a property checklist (equivalence assertion, overflow checks, bounds checks, unwinding assertions) with pass or fail for each. Below it, a large banner that reads "PROVED for every input within the bounds" or "COUNTEREXAMPLE".
6. **Counterexample panel** (on failure):
   - The input as hex byte chips, `expected` and `got` side by side with the differing field highlighted, and the failed property.
   - If the failing input class is missing from `edge_cases_considered`, a "model did not consider this" note.
7. **Benchmark:** horizontal bars for the reference, the current best and the candidate, in ns per call, with error bars, one group per `pub fn`.
8. **Decision banner:** accept, retry with feedback, reject (slower), or give up, with a one-sentence reason and an arrow into the next card.

**End-of-run summary:** a table per function (reference time, final time, speedup, attempts, counterexamples caught, proof time) and an "Export JSONL" button.

**Design note:** keep the verifier's voice visually separate from the LLM's. For example, use a neutral color for model reasoning and a distinct accent for proof results, so viewers can tell at a glance which claims are proved.

## 9. Test corpus

The corpus is a folder of known cases. It has two jobs: it is the regression suite for the pipeline, and it feeds the "Load example" dropdown. Because generated code (not a human) writes the harnesses, the corpus is the main evidence that the generated proofs actually check something.

```text
corpus/
  <case>/
    reference.rs        the paste, with annotations
    known_good/*.rs     hand-written faster versions that must PROVE
    known_bad/*.rs      subtly wrong versions that must FAIL (a comment names the bug)
    meta.toml           category, difficulty, expected Kani time, notes, source
  _invalid/*.rs         pastes the contract checker must reject
  _bad_reference/*.rs   valid pastes whose reference panics or overflows
```

`vlab corpus-test` runs every case and prints a table of verdicts and timings. It runs in CI.

### TODO: research and build the corpus

- [ ] Research which functions fit the contract and have real optimization potential. Target 25–40 cases across the categories below.
- [ ] For each case, write `reference.rs`, at least one `known_good`, and at least two `known_bad`: one the property tests should catch, and one subtle enough that only Kani catches it.
- [ ] Record each case's Kani time in `meta.toml`. Keep cases that take over 10 minutes out of the dropdown, but in the suite, tagged `stress`.
- [ ] Fill `_invalid/` with one paste per contract rule: float parameter, `Vec`, missing `@bound`, recursion, `unsafe`, `static mut`, more than 8 `pub fn`s.
- [ ] Fill `_bad_reference/` with references that overflow or index out of bounds on some valid input.

### Seed categories

These are unverified starting points. Check each against the contract and the benchmark.

| Category | Seed ideas | Why useful |
| --- | --- | --- |
| Bit manipulation | popcount, leading/trailing zeros, bit reverse, parity, `is_power_of_two`, next power of two, Gray code, Morton bit interleave | Fast proofs; classic SWAR rewrites |
| Branchless arithmetic | abs, min/max, clamp, sign, midpoint, saturating add/sub | Overflow counterexamples |
| Integer math | integer log2/log10, integer square root (`u32`), gcd (`u32`), division by a constant | Division stresses the solver; good timeout cases |
| Encoding | varint encode/decode/length, zigzag, hex of a fixed block, base64 of one 3-byte block, UTF-8 encode/decode of one code point | Real hot paths with sharp edge cases |
| Parsing and formatting | parse up to 10 ASCII digits, `u32` to decimal into `[u8; 10]`, ASCII case conversion of `[u8; 16]` | Bounded loops with real speedups |
| Checksums (≤ 16 bytes) | CRC-8/CRC-16, Adler-32, Fletcher-16, FNV-1a | Table-driven vs bitwise rewrites |
| Small fixed-size algorithms | sort `[u32; 4..8]`, median of 3 or 5, binary search in `[u32; 16]`, find a byte in ≤ 16 bytes, argmax of `[i32; 8]` | Multi-function modules with several loops |
| Bitsets | union, intersection, count and first-set on `[u64; 4]` | Word-level rewrites |

### Default example semantics (varint)

The varint reference must pin these behaviors down, because they are its spec:

- `decode` reads at most 10 bytes.
- An empty buffer, or a buffer that ends before a byte with the high bit clear, returns `Err(Truncated)`.
- No terminating byte within 10 bytes returns `Err(TooLong)`.
- A 10th byte greater than `0x01` returns `Err(Overflow)`.
- Overlong encodings are accepted: `[0x80, 0x00]` decodes to `(0, 2)`.
- `decode` returns the value and the number of bytes consumed. Equivalence includes the consumed count and the exact error variant.
- The reference uses explicit `wrapping_*`/checked arithmetic, so it never panics.

## 10. Build plan

Start with the riskiest piece. Effort figures are rough estimates for one person.

| Phase | Build | Exit criterion | Effort |
| --- | --- | --- | --- |
| 0. Spike | Install Kani; write the varint reference and a fast `decode` by hand; write one miter harness by hand | It proves, and a deliberately broken version yields a counterexample | 1–2 days |
| 1. Contract + generator | `vlab check` (syn contract checker), `vlab gen` (types split, proptest, criterion and Kani templates), reference sanity run | Five hand-picked pastes generate workspaces; their known-good versions prove and their known-bad versions fail | 4–6 days |
| 2. Corpus | Section 9 TODO, plus `vlab corpus-test` | ≥ 25 cases; every known-good proves, every known-bad fails, every invalid paste is rejected | 3–5 days, then ongoing |
| 3. Orchestrator | Node/TS service: stages with timeouts in Docker, SSE events, JSONL logs | A scripted run with hand-written candidates on 3 corpus cases emits the full event stream | 2–3 days |
| 4. LLM loop | Prompt builder, schema validation, guardrails, counterexample feedback, stop rules | Unattended runs on 10 corpus cases finish, with at least one accepted proof and one caught counterexample across them | 2–3 days |
| 5. Frontend | Paste screen with live contract check, run view, replay | Paste a corpus case, press Run, and every card section renders live | 3–4 days |

**Benchmark setup (phase 1):** use fixed-seed generated inputs and a warm-up, and report a confidence interval. Pin the CPU frequency if possible.

**`vlab` CLI contract:** every subcommand prints a single JSON object to stdout, exits with code 0 on a completed check whether it passed or failed, and exits nonzero only on an internal error. The orchestrator relies on this.

## 11. Risks and mitigations

| Risk | Effect | Mitigation |
| --- | --- | --- |
| A generated harness is vacuous (e.g. `@requires` excludes every input) | "Proved" means nothing | A `kani::cover!` reachability check in every harness; known-bad corpus cases must fail |
| A valid paste takes Kani longer than 10 minutes | The run ends in timeouts | Timeout is its own state with a reason; retry with another solver; warn on `u128`, division and non-constant multiplication |
| The model games the proof | A proof that means nothing | Harnesses are generated and the model never sees them; guardrails ban `reference::` calls and `cfg(kani)` |
| The contract is too narrow for code people want to paste | Many pastes rejected | Clear violation messages; widen in v2 (floats with bit-exact equality, bounded `Vec`) once the core works |
| The LLM never converges, or is right on the first try | No win, or no counterexample, in a run | Attempt budget and stop rule; the corpus shows which cases tend to produce each outcome |
| Benchmark noise | Fake wins or regressions | Fixed-seed inputs, warm-up, confidence intervals, 5% minimum gain |
| Running LLM-written code | Damage to the host | Every stage runs in Docker with no network and CPU, memory and time limits |
| The proof is at source level, not machine code | Pedantic objection | Name it as a trusted-compiler assumption |

## 12. Demo script

1. **Paste:** paste the varint module, or pick it from "Load example". The contract cards appear, one for each of the five `pub fn`s, showing bounds and unwind values.
2. **Run:** the setup strip goes green (workspace generated, reference proved panic-free).
3. **Watch the attempts:** for each card, read the strategy and edge-case list, view the diff, and watch property tests, benchmark and Kani resolve.
4. **The catch:** open a counterexample to show the exact input bytes, expected vs got, and whether the model listed that edge case.
5. **The fix:** in the next card, `response_to_feedback` names the bug, the diff fixes it, and Kani proves the result.
6. **Summary:** per-function speedups, attempt counts and counterexamples caught, all proved.
7. **Generality:** paste a second corpus case (e.g. a small sort or a checksum) and press Run again.
