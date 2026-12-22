# Going from one function to real changes — decisions

How to use: put an `x` in the box you want (`- [x]`). You can tick more than one where that makes sense.
Write anything else under **Your notes**. Then tell me "read the expansion decisions file".

**Where we are now:** the agent may change **one function**, and Verus proves the new version gives the same results as the old one.
- **What this produced:** two real wins, both small: `step_wave` ×1.14 and `region_offset` ×1.31.
- **Where the sweep came up empty:** in 6 of 10 crates there was nothing Verus could handle at all (floats, C wrappers, atomics, strings).
- **Spec writing is not the bottleneck:** the model lifted every target in 7–23 steps. Every failed lift was a tooling gap (since fixed), a real overflow, or per-CPU code.

**The idea being decided here:** let the agent change whatever it wants. Then work out where the change stops (its *boundary*) and prove old = new only there.

Each section has a ★ on the option I'd pick, with the reason.

---

## Status (updated 2026-12-22): your picks, and what is built

Built on branch `verus-region` (`vopt region REPO --pkg P`), tested end to end on a small fixture crate **without the model** (the OpenAI account has no credits, so no live run yet):

| Your pick | Status |
|---|---|
| E1-c: free edits, proved at the boundary | **Built.** The agent edits a candidate copy freely; `vlab region-check` finds what changed and what unchanged code can observe. |
| E2-a: tool computes the boundary; "try anyway" when big; one change at a time | **Built.** Name-based and conservative (`pub` fns, trait methods, callers by name; fns using a changed type, const or impl header; every method of a type whose layout changed). No size cap; the prompt tells the agent to make one change at a time. |
| E3-b: private type changes with a mapping proof | **Built and tested by hand** (a `u64` field split into two `u32` halves, proved through a view). Whether the agent can do this is what the live run will show. |
| E4-a/c: the agent writes the specs it needs | **Built**: only observable changed fns need contracts; the rest is up to the agent. |
| E5-b with E5-a fallback | **Built**: a harness benchmark (original vs candidate in alternating processes, worst of 3), and the crate's own criterion benches decide when they exist. The criterion path is untested (no fixture with benches yet). E5-c: future. |
| E7-b + E7-d | **b:** mostly unnecessary (iterators are supported; see the E7 finding). **d: built for crate functions only**: one may be marked `#[verifier::external_body]` with no specs and must stay unchanged; results list it. std calls Verus lacks (printing, I/O) still can't be black-boxed. |
| E8 guards | **Built**: tests/benches/harness read-only; observable signatures fixed; public API frozen; contracts proved on the original and carried unchanged; spec fns they use frozen; reviewed std specs byte-identical. No review agent. |
| E9-a: one agent | **Built** (one mini-swe-agent run per target, 150 steps by default). |
| E10-a: survey picks targets | **Reused.** |
| E6 floats | **Built 2026-12-21** (branch `verus-floats`): an IEEE 754 model for f64 and f32 as a trusted Verus library, validated against the hardware. Bit-exact contracts by default; error-bound contracts with `--float-tolerance`. With `--bound-agent`, an independent agent writes the bounds from the original code of exactly the changed functions, after optimizing, and they are frozen. See `spike/float_model/README.md`. |

**Soundness fix found while building (applies to the single-function mode too):** a contract like `final(self)@ == ...` only pins what the view keeps. If a type's view drops a field, a candidate could change that field unnoticed. Now `@` pins require a lossless view (`*self`, or a tuple of exactly all the fields), unless the type's layout changed (then every method of the type is checked). The `step_wave` result was not affected: its view was `*self`.

---

## E1. How much may the agent change?

- [ ] **a) One function (today).**
  - Pros: simplest proof; already works.
  - Cons: limited to small local tricks. Most big speedups span several functions.
- [ ] **b) One entry function plus everything it calls.** We pick the entry; the agent may rewrite anything below it.
  - Pros: a single proof statement; bigger rewrites possible.
  - Cons: we have to guess the right entry up front. The best change might reach outside that tree.
- [X] **c) Anything (★).** The agent edits freely; the tool computes the boundary afterward (see E2) and proves old = new there.
  - Pros: matches how a person optimizes; no guessing up front.
  - Cons: the boundary can come out huge (see E2); more Verus work per attempt.
  - Why ★: you asked for exactly this, and nothing else in the pipeline gets in the way.

**Your notes:**
- If we go with E1: b, wouldnt we basically have to go through every entroy point and optimize it that way? 
- Is doing that comparable better or worse than E1: c in terms of proof size and work? 

---

## E2. How do we find the boundary?

The boundary is the functions that **did not change but call something that did**, plus **public functions that changed**. Nothing outside the boundary can tell anything happened.

- [X] **a) The tool computes it (★).** We already diff every item in the crate before and after; that gives the changed set. Then we walk callers upward using rust-analyzer's call hierarchy (or rustc's own call graph).
  - Pros: mechanical; the agent can't game it.
  - Cons: traits, `dyn`, closures and function pointers blur the call graph. We'd have to be conservative ("anything that *might* call it"), which makes the boundary bigger.
- [ ] **b) The agent declares the boundary; the tool checks it.**
  - Pros: the agent can choose a tight, sensible boundary.
  - Cons: we still need (a) to check the claim, so this is extra work on top of it.
- [ ] **c) Public API is always the boundary.**
  - Pros: trivially correct.
  - Cons: usually far too big to prove. Proofs would rarely succeed.

**Also decide:** what happens when the boundary turns out bigger than N functions?
- [ ] **Reject the attempt** and tell the agent to make a smaller change (★, N = 10 to start).
- [X] **Try anyway.**

**Your notes:**
I think for the second question (> n functions), the agent should be instructued to make one change at a time when possible. Like don't do like 10 seperate optizmizations to things that don't need to be optimized together. If its changing 10 functions at once it should be because its doing something that needs those 10 to be done together.

---

## E3. May the agent change data types (struct layouts, field types, new caches)?

This is where the biggest wins come from: better layouts and cached values. It's also the hardest proof.

- [ ] **a) No type changes.** Only function bodies and signatures of private helpers may change.
  - Pros: proofs stay simple (same values in, same values out).
  - Cons: rules out caches, layout changes, and precomputed fields.
- [X] **b) Private types only, with a mapping proof (★).** If a type that isn't visible outside its module changes, the agent writes a function mapping new → old ("this new struct means this old one"). It then proves each boundary operation matches under that mapping.
  - Pros: unlocks the big wins; privacy keeps the boundary contained (only that module's functions can touch the type).
  - Cons: the mapping proof is real work for the model. Expect more failed attempts.
- [ ] **c) Any type, including public ones.**
  - Pros: maximum freedom.
  - Cons: a public type change alters the crate's API, so it's no longer a drop-in patch. Every caller in every downstream crate would be affected.

**Your notes:**
- Be conservative here. I woulud want to see whether the agent can actually do things tlike in B or if it jsut fails.  

---

## E4. Specs for the original functions inside the region

To prove "old boundary = new boundary", Verus needs to know what the **old** helper functions do too, not just the new ones.

- [X] **a) The agent writes a spec for every function in the region.**
  - Pros: flexible.
  - Cons: the work grows with the region size; more places to make mistakes.
- [ ] **b) The tool generates specs mechanically for simple pure functions; the agent writes the rest (★).** A function with no loops and no `&mut` can be copied almost word for word into a Verus `spec fn`.
  - Pros: removes most of the boring work, and mechanical copies can't be wrong in a way that helps cheating.
  - Cons: I have to build the translator. It only covers simple functions; loops still need the agent.
- [X] **c) Only the boundary gets a spec; the agent proves the insides however it likes.**
  - Pros: the least spec writing.
  - Cons: in practice Verus still needs facts about each helper it calls, so the agent ends up writing them anyway. Not really an option on its own.

**Your notes:**

---

## E5. How do we measure the speedup?

With one function, a microbenchmark was enough. A multi-function change has to be measured where it matters.

- [X] **a) Microbenchmark each boundary function on generated inputs (today's method).**
  - Pros: precise; works for any crate.
  - Cons: generated inputs may not look like real use. A change that's faster on random inputs could be slower on real ones.
- [X] **b) Use the crate's own benchmarks** (`cargo bench`, criterion) when it has them (★, with (a) as fallback).
  - Pros: the maintainers' own idea of what matters, which makes the result very convincing in a PR or tweet.
  - Cons: many small crates have none. Real benchmarks are slower and noisier.
- [ ] **c) The agent writes a realistic workload benchmark.**
  - Pros: works everywhere.
  - Cons: the agent picks the workload, so it could (even accidentally) pick one that flatters its change. Needs human review.
- [ ] **d) Profile a real program run** (e.g. run the emulator on a game).
  - Pros: the most honest "this program got faster" number.
  - Cons: a per-repo setup each time; slow.

**Your notes:**
- B fallback to A right now. mark C as something we need to do in the future
---

## E6. Floats

Rust float math is deterministic on a given machine, but Verus has almost no support for reasoning about floats. And most float speedups (reordering a sum, SIMD, fused multiply-add) change the last bits of the answer, so "exactly equal" is false for them.

- [ ] **a) Keep skipping float code (today).**
  - Pros: no work.
  - Cons: rules out audio, graphics, ML and other numeric code, which is a lot of real code. (Most of the empty crates in the sweep were float-heavy.)
- [ ] **b) Exact equality where the operations stay the same (★ to try).** Treat each float operation as a black box. The proof shows the new code does the *same float operations on the same values* — skipping, caching or reordering independent work — so the result is bit-identical.
  - Pros: sound; covers "remove repeated work" style speedups in numeric code.
  - Cons: can't prove SIMD or reassociation wins. It needs float-op stubs in our reviewed specs file (another trusted piece, though a small one).
- [ ] **c) "Within an error bound" proofs.**
  - Pros: would cover the big float wins.
  - Cons: research-grade difficulty. It's also a different, weaker claim than "same output", and much harder to tweet honestly.
- [ ] **d) Test-only for floats, clearly labeled "tested, not proved".**
  - Pros: easy; covers everything.
  - Cons: not a proof. It weakens the whole pitch if it's mixed in with proved results.

**Your notes:**
- will do more research here and we can deal with it later
---

**Finding (tested 2026-12-16):** vstd deliberately describes float `+ - * /` as a *relation*, not a function, because Rust doesn't guarantee which NaN bit pattern a float op produces. So even `x * y` computed twice is **not** provably equal (`spike/verus_support/float_eq*.rs`). E6-b would therefore need one extra trusted assumption: float ops are deterministic, with NaNs compared as "both NaN". That's a reviewable one-liner per op, but it is trust.

---

## E7. Code inside the region that Verus can't handle (iterator chains, traits, `dyn`, I/O)

The bigger the region, the more likely it contains one of these.

- [ ] **a) Reject the attempt.**
  - Pros: simple; always sound.
  - Cons: will block most multi-function changes in real code.
- [X] **b) The agent first rewrites it into a supported form (`iter().zip()` → index loop) and proves that rewrite too (★).** The rewrite only lives in the proof copy; the patch keeps whichever version is faster.
  - Pros: sound; the model is good at this kind of mechanical rewrite.
  - Cons: more steps per attempt; some things (I/O, `dyn`) can't be rewritten away.
- [ ] **c) Add more hand-reviewed std specs** (like `rem_euclid`) as gaps come up.
  - Pros: each one unlocks many functions.
  - Cons: each is a trusted assumption that has to be reviewed. Results must keep saying "trusts reviewed specs: …".
- [X] **d) Treat unsupported helpers as black boxes**, as long as old and new call them with the same arguments in the same order.
  - Pros: covers I/O and callbacks.
  - Cons: only works if the change doesn't touch how those helpers are called.

**Your notes:**
- We should do a hybrid approach of b and d which should let us rewrite whats needed then also treat the unsupported shit as black box. Can we somehow prove that the rewrite . 
---

**Finding (tested 2026-12-16), which answers your question:** most iterator code doesn't need a rewrite at all. Verus proves `zip`, `enumerate`, `map`/`fold`/`filter` with closures, `rev`, `skip`, `take`, `chunks`, `sum` and `collect` directly (`spike/verus_support/`). Proving "the rewrite is equivalent" works the same way as every other proof here: the iterator version and the index-loop version are both proved against the same spec (`zip_vs_index.rs` does exactly that). So whichever is faster can go in the patch. The rewrite (E7-b) is only needed for what vstd lacks: `windows`, `chunks_exact`, `step_by`, integer `pow`, `rem_euclid`, `/` by `NonZero`, printing.

---

## E8. Cheating guards when the agent may edit anything

Today the only thing allowed to change is the one new function, which is easy to police. With free edits:

- [X] **Tests and benchmarks are read-only (★, needed).** Any edit to them rejects the attempt.
- [X] **Signatures of boundary functions must not change (★, needed).** Otherwise it isn't a drop-in patch.
- [X] **Everything outside the region must be byte-identical after erasure (★, needed).** We already have this check.
- [X] **Specs for the original are written and frozen *before* optimizing starts (★).** The agent can't weaken a spec after the fact to make its change prove.
  - Pros: closes the main loophole.
  - Cons: if the optimized change grows the region, new specs are needed mid-run. Those then get reviewed by a separate agent call that never saw the optimization.
- [ ] **A second model reviews the final patch for readability** ("would a maintainer merge this?").
  - Pros: catches 256-arm `match` style junk.
  - Cons: adds cost; the reviewer can be wrong too.

**Your notes:**
- no need for a review agent
---

## E9. How the agent work is split

- [X] **a) One agent does everything** (find, rewrite, spec, prove).
  - Pros: simplest; it has full context.
  - Cons: a long-running agent drifts. It's also tempted to bend specs to fit its own change.
- [ ] **b) Three roles (★):** a *lifter* writes specs for the original region and they're frozen; an *optimizer* edits plain Rust freely; a *prover* proves new = old at the boundary.
  - Pros: the spec writer never sees the optimization, so it can't bend the spec. Each agent has a focused job.
  - Cons: more orchestration code; some context gets re-derived by each role.
- [ ] **c) Optimizer first, then lift both versions together.**
  - Pros: no lifting work for changes that turn out not to be faster.
  - Cons: the spec is written after seeing the change, which loses the anti-cheating benefit of (b).

**Your notes:**
- starrt with just a) I want to see how a coding agent can just handle all of this
---

## E10. How targets are picked

- [X] **a) The survey agent reads the code and guesses hot spots (today).**
  - Pros: works for any crate.
  - Cons: guesses. It might optimize code that rarely runs.
- [ ] **b) Profile a real workload, then target the hottest call trees (★ when a workload exists).**
  - Pros: speedups that matter; a much better tweet ("this program got X% faster").
  - Cons: needs a runnable workload per repo (E5-d).
- [ ] **c) You name the target.**
  - Pros: fastest.
  - Cons: depends on you knowing the codebase.

**Your notes:**
- can add profiles later
---

## E11. What to build first

- [ ] **a) E1-c + E2-a + E3-a + E8 (free edits across functions, no type changes) (★).** Smallest working version of "change anything, prove at the boundary".
- [ ] **b) Same plus E3-b (private type changes with a mapping proof)** in one go.
- [ ] **c) E6-b (floats with exact equality) first**, since floats are what blocked most crates.

**Your notes:**
