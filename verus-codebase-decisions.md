# Verus on real codebases — decisions

How to use: put an `x` in the box you want (`- [x]`). You can tick more than one where it makes sense.
Write anything else under **Your notes**. Then tell me "read the decisions file".
(Not committed. Steps d and e are paused.)

---

## Status (updated 2026-12-22): what is built and what isn't

| Decision you picked | Status |
|---|---|
| B1-b: prove inside the real crate, on a scratch copy, caching fixed | **Built.** Unchanged reruns about 0.5 s, edits about 0.6–1.5 s. |
| B1-c: extraction as a fallback | **Not built.** All 13 packages we tried built on Verus's Rust version, so it was never needed. |
| B2-a: mark unprovable functions "tested-only" | **Not built.** A function that can't be proved is skipped (reported UNSUITABLE), not kept as tested-only. |
| B2-e: human-reviewed std spec file | **Built** (`python/vopt/crate/std_specs.rs`, one spec so far: `i64::rem_euclid`). Each result lists the reviewed specs its proof relied on. |
| B2-d: upstream NonZero division fix | **Drafted** (`docs/upstream/vstd-nonzero-div-rem.md`); you're submitting it. Re-tested: still needed, `x / nonzero` is still rejected. |
| B3-a: freeze atomics, prove the pure parts | **Built, as the "same atomic trace" model (2026-12-20, region mode).** Atomic operations go through trusted wrappers that log them to a ghost trace; a changed function must perform the same atomic operations in the same order with the same arguments, and everything between them is proved. Covers the pure-parts case. Fences and atomics inside black boxes are rejected. |
| B3-d: Loom / stress tests | **Stress tests built** (the crate's tests rerun 50 times on the patched crate when the change touches atomic code; `--stress-runs`). Loom skipped: no atomic operation can change under the trace model. |
| B4-c: mini-swe-agent | **Built**, for the survey and the lift. |
| rust-analyzer as a navigation tool | **Not built**; the agent uses ripgrep, sed and cargo. |
| ripgrep | **Built.** |
| B5: Python, OpenAI only | **Built** (`python/vopt`). Crate mode has the CLI and JSONL logs; streaming crate runs to the React UI is not built. |
| Floats (not one of these decisions) | **Built 2026-12-21**: IEEE 754 model (f64, f32), bit-exact or error-bound contracts, bounds frozen by an independent agent. See `spike/float_model/README.md`. |
| C: try all the targets plus one AI library | **Done**: rust-dos (gus, soundblaster, mt32, nuked-opl3), wie (core-arm, util), Firewheel, opool, qdrant. systemless was not surveyed (OpenAI spend limit). |

**Claims re-checked against Verus (2026-12-16, `spike/verus_support/`):**
- **Still true:** B1's caching fix; B2's NonZero gap; B3's point that an atomic `load` tells Verus nothing about the value.
- **Wrong:** the pipeline's prompts said iterator chains, closures and trait-generic code weren't supported. They are: `zip`, `map`, `fold`, `enumerate`, `filter`, `chunks` and the rest all prove. Fixed in the prompts. This likely cost us qdrant's hot loops.

---


## B1. Running Verus inside the real crate: the 25–40 s slowdown was a caching bug, now fixed

### What I got wrong earlier
I said `cargo verus` re-verifies all of vstd on every run and that this can't be avoided. That was half right.
- **What happens:** it re-verifies vstd only because **cargo thinks vstd's build settings changed**, so cargo throws away the cached copy.
- **There are two causes:**
  1. **The Z3 path looks different every time.** The `verus` program sets an environment variable `VERUS_Z3_PATH=.../verus-arm64-macos/./z3` while building vstd, and cargo saves that value. On the next run, cargo sees the variable unset in our shell, decides "changed", and rebuilds.
     - **Fix:** set `VERUS_Z3_PATH` ourselves to exactly that value before running.
  2. **The command changes.** Switching between `cargo verus verify` and `cargo verus focus`, or adding extra flags (`-vv`, `-- --time`), changes the saved settings too. Each change causes one rebuild.
     - **Fix:** always run the exact same command.

### Measured after the fix
| Run | Before | After |
|---|---|---|
| Tiny crate, unchanged rerun | 24.2 s | **0.1 s** (nothing to redo) |
| Tiny crate, after an edit | 23.6 s | **0.6 s** |
| Real ringbuf crate, first run on a fresh copy | about 40 s | 17 s (one time only) |
| Real ringbuf crate, after an edit | about 40 s | **0.67 s** |

So running inside the real crate is now **as fast as our separate workspace**. What remains is a one-time build of about 17–25 s per copy of a crate.

### What "in-crate" (B1-b) actually does
1. **Copy:** make a scratch copy of the user's crate. Never their repo; we only send them a patch at the end.
2. **Add Verus:** add `vstd` as a dependency and pin the toolchain to Verus's Rust version.
3. **Spec:** wrap the target function in `verus!{}` with its spec (the reference), next to the faster candidate.
4. **Verify:** run `cargo verus verify` with the Z3 path pinned. About 0.6 s per attempt.
5. **Finish:** if it's proved, delete the proof scaffolding, splice the faster version into the crate, run the crate's own tests and benchmarks, and produce a patch.

The win over extraction (B1-a): **nothing has to be copied out of the crate**. The function keeps its real types, its real neighbors and its real callers. With extraction, the copy must match the original exactly, and in messy code that's the hardest part.

### Why it still has costs (smaller now)
- **The user's dependencies must build on Verus's pinned Rust version** (1.100.1). If some don't, B1-b fails for that crate and we fall back to extraction.
- **Verus has to parse the whole crate.** Code outside `verus!{}` is just compiled, which is fine; but odd macros or build scripts can still break the Verus build.
- **The Z3-path fix is undocumented** behavior of this Verus version. A future version could change it, so we'd check for it on upgrades (one line in our tool).

### Options
- [ ] **B1-a. Extract the function into our workspace.**
  - Pros: works even when the crate won't build under Verus; full control.
  - Cons: the copy has to match the original, so we need an extraction agent plus a fidelity check, which is the most fragile part.
- [X] **B1-b. In-crate on a scratch copy, with caching fixed.**
  - Pros: about 0.6 s per proof; real types and context; no extraction step.
  - Cons: the user's dependencies must build on Rust 1.100.1; one-time build of about 20 s per crate; relies on the undocumented Z3-path behavior.
- [X] **B1-c. B1-b first, B1-a as a fallback** when the crate doesn't build under Verus.
  - Pros: best of both.
  - Cons: two code paths (but the extraction path only runs when needed).

**My recommendation (changed):** B1-c. The in-crate run is no longer slow, and it removes the extraction step, which is the hardest part.

Your notes:

### Answers to your notes

**"Why was this a huge issue?"**
- Each optimization needs many prover runs: a proof attempt plus up to 6 repairs per candidate, times several candidates.
- At 25–40 s per run, that was minutes of overhead per function and fatal for live demos.
- It's **no longer an issue**: about 0.6 s per run after the fix.

**"Is the main thing that we want to be sure the builtin's behavior isn't too modified?"**
No. The re-verification was not a safety check on std. It was a caching mistake: cargo thought vstd's build settings had changed and rebuilt it.
- **What vstd is:** a set of specs that say what std functions do, e.g. "`u64::leading_zeros` returns the number of leading zero bits".
- **These specs are trusted**, not checked against std's real code, whether or not vstd gets re-verified.
- **What re-verifying vstd checks:** only that vstd's own internal proofs hold, and they don't change between our runs. Skipping it loses no safety.

**"What if the original uses a builtin but the faster version doesn't (or the reverse)?"**
That's fine, as long as the builtin has a spec that **fully determines its result**. Example:
- **Original:** `x.leading_zeros()`.
- **Candidate:** a hand-written bit trick.
- **The spec:** the reference's spec says the output equals the *mathematical* leading-zero count, taken from vstd's spec for `leading_zeros`.
- **The proof:** Verus proves the bit trick produces that same number.

The reverse works the same way.

It breaks when a builtin's spec is weak or missing:
- **Weak spec:** e.g. vstd says a hash function returns "some u64". The output can't be pinned down, so that function becomes tested-only.
- **Atomics:** these are the extreme case. A load returns "some value", which is why section B3 keeps them unchanged.

**"Why do we need specs at all? Isn't the spec just that the two are equal?"**
Conceptually, yes: the only property we want is `candidate(x) == original(x)` for every `x`. But Verus can't state that directly.
- **Two kinds of function:** Verus separates *spec* functions, which are pure math and can appear in specs, from *exec* functions, which are the real Rust code. A spec **can't call real code**, so we can't write `ensures result == original(x)`.
- **What Verus knows about a call:** whenever Verus sees a call to real code, it only knows what that function's `ensures` promises. So even a "relational" test harness, which calls both and asserts they're equal, needs each function to have an `ensures` that pins down its output.
- **So we describe the original's output in math.** In practice that math is just **a copy of the original's code written as a spec function**, like we did for varint. It isn't a separate design document; it's the "equals the original" statement written in the only form Verus accepts.
- **We check that copy mechanically:** the spec must pin every output, and the reference must compile to the original's exact code.

This is the main tradeoff against **Kani**. Kani runs the actual code of both versions symbolically and checks they're equal, so it needs no specs. But it only checks inputs up to a size limit and slows down badly on loops and heap data. Verus works for every input size but needs that one copied spec.

---

## B2. Why some standard-library calls can't be proved, and why stubbing didn't work

### What happened
- **Verus can only reason about a function it has a spec for.** A spec is a statement like "`a / b` returns the mathematical quotient." vstd provides specs for a lot of std, but not everything.
- **The gap I hit:** ringbuf's `ranges()` does `start / capacity` where `capacity` is a `NonZeroUsize`. vstd has division specs only for `usize / usize`, not for `usize / NonZeroUsize`.

### Why my stub didn't work
- **I wrote a stub.** It's a trusted "assume this spec" line (`assume_specification`) saying `usize / NonZero` = `usize / n.get()`. Verus accepted the stub.
- **But the call never reaches it.** In Verus, operators like `/` don't go to the individual function. They go through vstd's spec for the `Div` trait, and that spec only covers the type pairs vstd lists. For any other pair, the "is this division allowed?" condition is an unknown, so it can never be proved.
- **We can't add the pair ourselves.** We'd need to write `impl DivSpecImpl<NonZero<usize>> for usize`. Rust's orphan rule forbids that outside vstd, because the trait and both types belong to other crates.

### The upstream fix
- **The change:** add about 20 lines to vstd's `std_specs/nonzero.rs`. They implement `DivSpecImpl` and `RemSpecImpl` for `usize` with a `NonZero<usize>` right-hand side. The "allowed?" condition is always true (it can't panic), and the result is `self / rhs.get()` or `self % rhs.get()`.
- **The process:** a PR to `verus-lang/verus`. It's small and uncontroversial, but it only helps us after a release, so it isn't immediate.

### Stubs in general (pros and cons)
- **Pro:** a stub unlocks any std function in minutes.
- **Con:** stubs are *trusted*. A wrong stub silently makes proofs unsound: Verus proves things that aren't true. So stubs must be human-reviewed and **never written by the LLM**.
- **Con:** a stub doesn't help when the call goes through a trait, as with operators (shown above).

### Options for gaps like this
- [X] **B2-a. Mark the function tested-only.** Pros: zero risk, zero work. Cons: that function gets no proof.
- [ ] **B2-b. Local vstd patch.** Fork vstd, add the missing impls, and use our patched copy. Pros: fixes it now, and in the right way. Cons: we maintain a fork and must rebuild vstd. Each patch is trusted code, so it needs review.
- [ ] **B2-c. Audited rewrite rules.** Keep a small human-reviewed list of equivalent rewrites, e.g. "`x / nz` means `x / nz.get()`". The "copy matches original" check allows exactly those rewrites. Pros: no fork; each rule is one line and easy to audit. Cons: another trusted list. The check works on tokens, so it can't see types and a rule could fire where it shouldn't; we'd need care there.
- [ ] **B2-d. Upstream the fix to Verus** as well, whatever else we pick. Pros: the gap eventually disappears for everyone. Cons: takes time, and it's a public contribution (I'd draft it, you'd submit).
- [X] **B2-e. A human-reviewed stub file** for plain function calls (not operators). Pros: covers most std gaps quickly. Cons: it's trusted code that someone has to review.

**My recommendation:** B2-a now plus B2-e for ordinary function calls; B2-b only if operator gaps come up a lot.

Your notes:

---

## B3. Why not prove *everything*, including the atomics and unsafe code?

We *can* fully prove plain arithmetic: any inputs, no limits. The problem is the parts around it.

### Atomics (`AtomicUsize::load`, `store`, `compare_exchange`, ...)
- **vstd's spec for real atomics says nothing about the values.** A `load` returns "some number", because another thread could have changed it at any moment.
- **Consequence:** if the original and the faster version each do a load, Verus treats the two results as unrelated numbers and can't prove the outputs match.
- **Real answers in Verus need a rewrite:** Verus's own atomic types (`PAtomic`, `atomic_ghost`) plus invariants. That means rewriting the user's code to use different types, so we'd no longer be proving *their* code.

### Memory orderings (Relaxed, Acquire, Release)
- Verus doesn't model weak memory, so it can't justify changes that touch orderings.
- In practice we must never change them anyway.

### Raw pointers and `MaybeUninit`
- Verus handles these with "permission tokens" passed as extra ghost arguments. The user's code doesn't have those, so again we'd have to rewrite it.

### Options
- [X] **B3-a. Prove the pure parts only (my current approach).** Leave every atomic, pointer and unsafe operation exactly as written, in the same order with the same arguments. Pull the arithmetic between them into a pure function, optimize and prove that, and put it back.
  - Pros: sound, needs no rewrite of the user's code, works today.
  - Cons: wins are limited to the arithmetic. We also need a mechanical check that the frozen parts really are unchanged.
- [ ] **B3-b. Prove the side-effect sequence is identical.** Treat each atomic operation as an outside oracle. Prove the candidate makes *exactly the same sequence* of atomic calls with the same arguments and returns the same result for the same oracle answers.
  - Pros: covers whole functions that mix atomics and logic, e.g. a CAS loop with cheaper math inside.
  - Cons: we must wrap atomics in a ghost-tracked interface during verification; about 1–2 days to build. It still can't reorder or remove atomic operations.
- [ ] **B3-c. Full concurrent verification** (Verus atomics and invariants, or a separate tool).
  - Pros: proves real concurrency properties.
  - Cons: requires rewriting the user's code; heavy proofs; not something an automated optimizer can do to arbitrary code today.
- [ ] **B3-d. Test-only coverage for the concurrent parts.** Run Loom or Shuttle schedule exploration on the spliced-back crate.
  - Pros: catches races the proof doesn't cover.
  - Cons: testing, not proof.

**My recommendation:** B3-a now, B3-b next if the targets have lots of CAS-loop logic, and B3-d as a cheap safety net.

Your notes:
Shouldn't we just do B3-A then make sure to have B3-D anyway? Then we can deal with the other options later?
---

## B4. Use an existing coding-agent framework instead of building our own

Agreed: there's no reason to rebuild this. The "agent" here has to:

1. Find the target function.
2. Find what it calls.
3. Pull those pieces into the vlab workspace.
4. Run `vlab` to check the extraction.
5. Fix the extraction when the check fails.

Options:

- [ ] **B4-a. OpenAI Agents SDK (TypeScript), inside our existing orchestrator.**
  - Pros: same language and same OpenAI setup we already use; we define 5–6 tools (search, read file, `rust-analyzer` lookup, write file, run `vlab`). The loop, retries and tracing come from the SDK.
  - Cons: we still write the tools themselves (small work).
- [ ] **B4-b. Codex CLI (`codex exec`) as a subprocess.** Give it a task prompt and the repo, and it navigates and edits on its own.
  - Pros: nearly zero code; strong at navigating code out of the box.
  - Cons: less control over what it touches. Harder to stream its steps into our UI. Its sandbox and permissions need setting up. Harder to enforce our rules mid-run.
- [X] **B4-c. mini-swe-agent / SWE-agent / OpenHands.**
  - Pros: research-grade, well tested on repo tasks.
  - Cons: Python. Mismatched with our TypeScript and Rust stack and heavier to integrate.
- [ ] **B4-d. Aider.**
  - Pros: good at editing.
  - Cons: built for chat-style editing, not as a component inside another program.

Code-navigation helpers to use instead of hand-written analysis (tick any):

- [X] **rust-analyzer** (go-to-definition and call hierarchy via LSP). It's the most accurate.
- [X] **ripgrep / ast-grep.** Fast and simple, but they only match text or syntax and don't know types.
- [ ] **A `syn`-based slicer (would need to be built).** It would start from the target function and collect its helpers and types across files to give the agent starting context. What exists today is much smaller: a name-only call graph inside one pasted file (`rust/vlab/src/contract.rs`), used for recursion checks and reachability. It is not a crate slicer. Mostly unnecessary if we go with B1-b (proving inside the crate).

How these fit together: the agent framework supplies the loop (think, call a tool, read the result, repeat). The helpers above are tools it calls, or context we give it up front. They don't replace the agent; they make its navigation faster and less error-prone. Navigation mistakes can't slip through, because the compiler, the proof, the "same code" check and the tests all catch a wrong definition or a missing helper. Better navigation therefore saves turns and cost but doesn't add correctness.

**My recommendation:** B4-a, starting with only ripgrep, file reading and `cargo check`. Log how many turns the agent spends navigating. Add rust-analyzer only if real targets show it wasting turns on ambiguous names (trait methods, generics, macros) or picking the wrong definition. Our rules (the guard, the copy-matches check, the proof) stay outside the agent as the judge, so the agent can't cheat them.

Your notes:

---

## B5. Orchestrator language, and supporting any model

Today the orchestrator (the loop that calls the LLM, runs `vlab`, and streams events to the UI) is about 1,900 lines of TypeScript and talks to OpenAI only. The Rust `vlab` tool and the React UI are separate and wouldn't change.

- [ ] **B5-a. Port the orchestrator to Python, use LiteLLM for models and mini-swe-agent for the coding agent.**
  - Pros: works with any provider or local model through one interface; uses the Python agent ecosystem directly; familiar to research and open-source contributors.
  - Cons: 1–2 days to port; two languages for the event format, so we'd define it once as a schema and generate both sets of types from it.
- [ ] **B5-b. Keep TypeScript, make it model-agnostic there** (Vercel AI SDK, or any OpenAI-compatible endpoint such as OpenRouter, Ollama or vLLM).
  - Pros: no port.
  - Cons: we'd build our own agent loop or use a TypeScript agent SDK; the Python agent frameworks are out of reach.
- [ ] **B5-c. Hybrid: keep TypeScript, run a Python agent as a subprocess** that writes the same JSON event stream.
  - Pros: smallest change now.
  - Cons: the logic is split across two languages for good; harder to follow and debug.

  B5: I want to change to python but dont' worry about making it model agnostic yet i think it should be ok right now? LIke just support openai in python we can deal with making it model agnostic later

  **Answer:** Fine. OpenAI only for now. mini-swe-agent goes through LiteLLM anyway, so another model later is mostly a config change.

  **Architecture (open-source tool first, still demoable):**
  1. **Core = a Python library.** It holds the loop, the agent and the calls to `vlab`. It never prints or serves anything; it emits typed events through a callback.
  2. **CLI = the main open-source interface.** `<tool> optimize path/to/crate --fn NAME` shows readable progress, writes a JSONL run log, and outputs a patch file plus a report.
  3. **Event format = the contract.** Define it once as a schema and generate the Python and TypeScript types from it, so the UI never drifts from the core.
  4. **FastAPI later.** A thin layer of about 150 lines mirroring today's `server.ts`, which has 5 endpoints, streaming events to the existing React UI. Add it when a live demo is needed.

  **Demo safety net:** the UI already replays saved JSONL runs. Record good runs and replay them, with no live API or timing risk.

  **Rules that keep the demo possible:** no printing inside the core, and no changes to the event format outside the schema.

Agent framework, if Python:
- [X] **mini-swe-agent:** tiny, bash-only agent, any model via LiteLLM, easy to sandbox and read.
- [ ] **SWE-agent:** more features and configuration, heavier.
- [ ] **OpenHands:** a full platform (Docker, its own server); overkill to embed as one step.

Caveat: proof-writing quality varies a lot between models. Open models will likely need more repair rounds.

**My recommendation:** B5-a with mini-swe-agent, done *before* building the agent work for steps b and c, so that new code doesn't have to be written twice.

Your notes:

---

## C. Target: real, not-super-mature code from GitHub

I searched GitHub for active Rust *applications* (not polished libraries) with 20–600 stars that use both atomics and `unsafe`. Note: 30 is the search tool's page limit, so "30+" means at least that many files.

| | Repo | Stars | Files with atomics / unsafe | Why it might have wins |
|---|---|---|---|---|
| [ ] | `dividebysandwich/rust-dos` (DOS/Win9x emulator, SB16/GUS/MT-32 sound) | 108 | 30+ / 30+ | CPU decode, audio mixing, VGA conversion: hot arithmetic loops in young code; threads for audio |
| [ ] | `benletchford/systemless` (classic Mac 68k/PPC emulator) | 75 | 22 / 30+ | Instruction decode and flag computation: classic optimization targets |
| [ ] | `dlunch/wie` (J2ME/WIPI emulator) | 212 | 30+ / 21 | VM interpreter loops and bytecode handling |
| [ ] | `BillyDM/Firewheel` (game audio engine) | 328 | 13 / 15 | Real-time audio thread and lock-free messaging; DSP kernels. More mature than the others |
| [ ] | `fereidani/opool` (lock-free object pool) | 45 | 5 / 3 | Small and focused, but it's a library and probably already tuned |
| [ ] | Keep searching (tell me a domain: networking, databases, codecs, ...) | | | |

**My recommendation:** `rust-dos`. It's the most real-world and least polished; emulator hot paths are usually pure arithmetic, which fits B3-a; and its audio threads give real concurrency around them. `systemless` is my second choice.

Your notes:
- Honestly why not try the pipeline on all of them? That was we can just see results across a bunch of libraries. I would also like to test on one library focused on something relavent to AI with > 1000 stars. maybe not the most mature thing ever but I really want to see if we can find a cool optimization. 

- The way I want to do this is drop a twitter post about my tool optimizing some shit really well in order to get some clout.
---

## Anything else?

Your notes:
