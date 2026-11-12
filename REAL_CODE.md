# Taking the optimizer to real code

A discussion document, not a plan. It covers the open decisions for moving from hand-picked pure
modules (varint, sort8) to real, messy Rust. Most sections lay out options and tradeoffs without
picking one. Where there is a leaning, it is marked as such.

Two horizons run through everything:

- **Demo:** paste or point at one realistic, messy file, optimize it, and prove it. It has to finish
  on a laptop within a few minutes on camera.
- **Product:** run on real crates in real repos, and ship PRs that come with honest evidence.

Contents:

1. Unit of work: function, file, or crate?
2. Black-box stubs, counterexample-guided refinement, and contracts
3. Evidence levels and escalation
4. Inputs for real types: derive, constructors, invariants
5. Backends: Kani, SMT, Verus, SAW, Lean
6. Key problems for a realistic messy-code demo

---

## 1. Unit of work: function, file, or crate?

> Status: undecided on purpose. The demo wants "optimize a file"; the product probably wants
> "in place, one function at a time".

### What "optimize a file" actually means

The current demo already optimizes a file. The model rewrites the whole module, and we prove each
`pub fn` equivalent separately, with every private helper inlined. So "file vs function" is really
two separate questions:

1. **What may the AI change?** Only `f`, or anything in the file (private helpers, constants, new
   helpers)?
2. **What is the equivalence boundary?** What must stay observably identical? Today it is every
   `pub fn`. Private functions may change freely, as long as the `pub` surface behaves the same.

Letting the AI change the whole file while proving only the `pub` surface is what gives it room for
cross-function wins: merging two passes, caching a value between helpers, deleting a helper. That
freedom is also what makes proofs large, because every proof inlines everything a `pub fn` reaches.

### The options

| Option | What the AI changes | What we prove | Fits demo? | Fits product? |
|---|---|---|---|---|
| A. Paste a pure snippet (today) | Whole snippet | Each `pub fn` | Yes, but toy-like | No |
| B. Paste a messy file | Whole file | Each `pub fn` / `pub` method | **Yes** | Partly |
| C. One function, in place in a crate | `f` (plus allowed helpers) | `f` | Weak visually | **Yes** |
| D. One file, in place in a crate | Any non-type item in the file | Each `pub` item of the file | Yes | Yes, if proofs scale |
| E. Multi-file / cross-module | Anything | Crate public API | No | Eventually, maybe never |

B and D are the same semantics in different plumbing: pasted into a scratch workspace, or edited
inside the real crate. Whatever we build for B can grow into D.

### What makes file-level hard

**Types are shared, and must not be duplicated.** If the file defines `struct Order`, the frozen
original and the candidate must use the same `Order`. Two copies would be different types and could
not be compared. Today we handle this by splitting frozen types into `types.rs`. In place, we would
keep types where they are, forbid the AI from editing them, and copy only the function and method
bodies into the frozen original.

**Trait impls cannot be duplicated.** Rust allows exactly one `impl Display for Order`, so we cannot
keep an "original" copy beside the new one. The original trait impl has to be rewritten into free
functions (`fn Order__fmt__original(&self, f)`) for the harness. Inherent methods are easy to copy
under a new name; trait methods are not. Generic code (`impl<T: Trait>`) has to be proved at a
concrete type.

**Data-layout changes break "same type in, same type out".** The biggest real-world wins are often
representation changes: array-of-structs to struct-of-arrays, `Vec<String>` to one buffer plus
offsets, `HashMap` to a sorted `Vec`. Those change the types, so "identical outputs" no longer even
type-checks. The standard answer is an **abstraction function** `abs(new_repr) -> old_repr`, used to
prove `abs(f_new(abs⁻¹-ish inputs)) == f_old(inputs)`. The AI could write `abs`, and a wrong `abs`
only causes failures, never false proofs (as long as `abs` is applied on the output side). This is
genuinely harder and probably out of scope for the demo, but it is where large speedups live.

**Proof size scales with reach, not with the diff.** A one-line change to `f` in a 2,000-line file
still makes Kani inline everything `f` reaches. Without stubbing (section 2), file-level proofs
either work for small self-contained files or time out.

**Where do edits stop?** File-level lets the AI touch `pub` signatures, `use` lines, constants and
attributes. Guardrails would need to say: signatures of `pub` items are frozen, type definitions are
frozen, no new `pub` items, and nothing outside the file changes.

### Tensions to resolve later

- The demo wants a **visually big diff** (a whole file transformed). Proof cost wants a **small
  diff**. One middle ground: let the AI change the whole file, but run one proof per `pub` item that
  actually changed (we already fingerprint changed functions), with unchanged callees stubbed.
- Paste mode (B) is easy to demo and fully controlled. In place (C/D) is honest about real code but
  has messy setup: worktrees, the crate's own build, Kani compiling all dependencies.
- **Possible path:** build B for the demo with the in-place design in mind (same harness generator,
  same stubbing), so that D becomes plumbing rather than a rewrite.

---

## 2. Black-box stubs, counterexample-guided refinement, and contracts

> Leaning: this is the core scaling mechanism. The interesting design is the **refinement policy**:
> when to inline a helper, when to give it a contract, and when to give up.

### The base mechanism

Every helper that is unchanged between the original and the candidate is replaced, on both sides, by
a **memoizing black box**: same arguments, same result, otherwise any value (an "uninterpreted
function"). Kani then proves:

> new `f` == old `f` **for every possible behavior of the black-boxed helpers**

That is stronger than we need, so it is sound, and far cheaper to prove.

### The refinement loop (CEGAR)

```
stub every unchanged helper
loop:
  run Kani
  proved          -> done (evidence: "proved, helpers H1..Hn black-boxed")
  timeout         -> escalate (section 3)
  counterexample  -> replay it on the REAL code (real helpers)
      real outputs differ -> genuine bug: reject the attempt, feed it back to the model
      real outputs agree  -> spurious: a black box returned something the real helper never would
                             -> find the culprit helper, refine it, loop
```

**Finding the culprit is mechanical.** During replay, for each stubbed call, compare the value the
stub returned in the counterexample against what the real helper returns for the same arguments.
The helpers whose values do not match are exactly the ones whose abstraction was too loose. No
guessing is needed.

### How to refine a culprit helper

| Refinement | What happens | Cost | When it fits |
|---|---|---|---|
| **Inline** it | Use the real helper, on both sides | Proof grows by the helper's reach | Small helper, no loops or heap |
| **Inline one level** | Real helper, but its own callees stay black-boxed | Moderate | Big call trees |
| **Contract** it | Replace the black box with "any value satisfying postcondition P"; prove once that the real helper satisfies P | One extra proof, then cheap | Big helper, and the missing fact is simple ("output ≤ input", "result is sorted") |
| **Give up** on the proof | Report "tested, not proved" | None | Loop does not converge within budget |

### Escalating to contracts

Your idea of escalating to contracts "based on some condition" fits naturally:

- **Who writes the contract?** The AI, from the spurious counterexample. "The stub returned
  `apply(r, 5) = 7`, but the real `apply` never increases the total" turns into
  `#[kani::ensures(|out| *out <= t)]`.
- **Why is that safe?** Kani proves the contract against the real helper
  (`#[kani::proof_for_contract]`) before using it in place of the helper (`#[kani::stub_verified]`).
  - A contract that is **too strong** (false) fails its own proof, so it is rejected.
  - A contract that is **too weak** keeps producing spurious counterexamples, so we refine again or
    inline.
  - **AI-written contracts never weaken soundness.** They only cost attempts.
- **Caching is a big win.** The helper is unchanged, so its contract proof stays valid across every
  attempt in the run, and across runs, until the helper's code changes (keyed by its fingerprint).
  The cost is paid once.
- **Possible conditions for choosing contract over inline:**
  - Estimated inline cost: formula size or solve time from earlier attempts, the helper's loop
    bounds, heap use.
  - Number of call sites: many calls make inlining expensive.
  - Whether the missing fact looks simple: one comparison or range is easy to contract; "returns the
    SHA-256 of the input" is not.
  - Budget left for this function.

### Where stubbing is unsound (must detect, not just hope)

A memoizing black box assumes the helper is a **function of its arguments**. That is false when the
helper:

- reads global or `static` state, thread-locals, `Cell`/`RefCell` contents behind `&`, time,
  randomness, the environment, or does I/O;
- mutates through `&mut` arguments, which the stub must model as "the same arguments produce the
  same mutation";
- panics on some inputs, which the stub must model as "may panic, consistently for the same
  arguments".

A purity analysis on the helper (syn or MIR level) decides whether it may be stubbed. Impure helpers
can either be inlined, or stubbed with the relevant state added to the memo key. That is possible for
explicit statics, and hopeless for I/O.

### Other known issues

- **Memo tables need bounds.** The number of calls bounds the table size, which ties back to loop
  unwinding.
- **Trait-object calls** (`dyn Trait`) can be black-boxed per method. Kani otherwise expands every
  implementation it can see.
- **Convergence:** each refinement makes the formula bigger. Cap the refinement rounds, and fall back
  to the "tested" level when the cap is hit.
- **Evidence must record the assumptions:** which helpers were black-boxed, which contracts were used,
  and under which bounds those contracts were proved. Bounded contract proofs stack their bounds
  onto the main proof.

---

## 3. Evidence levels and escalation

> Leaning: model this as a **proof planner** that moves a function between tools and settings, not
> as a fixed pipeline. The planner, and how honest its evidence records are, is probably the most
> novel part of the system.

### Evidence is a partial order, not a ladder

"Proved with small bounds, real helpers" and "proved with full bounds, black-boxed helpers" are not
comparable: each is stronger along a different axis. The axes are:

- **Input coverage:** tested, then bounded proof (small bounds), then bounded proof (full bounds),
  then unbounded proof.
- **Assumptions:** none, then black-boxed helpers (deterministic), then verified contracts, then
  unverified assumptions (for example, a trusted constructor invariant).
- **Backend trust:** Kani with SAT, Kani with SMT, Verus, SAW, Lean. Each has its own trusted
  computing base.

Each accepted change should carry an **evidence record**: tool and version, solver, bounds, stubs,
contracts (with their own evidence), assumptions, and fuzz count. The UI label (green, teal or amber)
is computed from the record. The record is what a reviewer or auditor reads.

### Escalation ladder (cheap to expensive)

| Step | Tool | Typical time | Triggers moving up |
|---|---|---|---|
| 0 | Guardrails + compile | ms–s | always passes through |
| 1 | Differential fuzzing | seconds | passed: try a proof |
| 2 | Kani, small bounds, all unchanged helpers stubbed | seconds–minutes | proved: try full bounds |
| 3 | Kani, full bounds, stubbed | minutes | spurious counterexample: refine (section 2) |
| 4 | Kani with refinements (inline / contracts) | minutes+ | timeout: try other solvers (section 5) |
| 5 | Other solvers, or the SMT backend | minutes+ | timeout because of loops or size: go unbounded |
| 6 | Unbounded: Kani loop contracts or Verus, with AI-written invariants | minutes–hours | fails: de-escalate |
| 7 | Interactive (Lean via Aeneas) | human time | out of scope for automation (research) |

### De-escalation

De-escalation is not failure. It produces weaker, honestly labeled evidence:

- Full bounds time out: report "proved for smaller bounds" (step 2's result).
- Every proof fails to finish: report "tested, N inputs, coverage X%".
- Contract proofs time out: fall back to inlining, or to "tested".

### Policy questions

- **What is auto-accepted?** For example, "green only": bounded proof at full bounds, with
  deterministic-helper stubs allowed. Everything else becomes a PR that needs human review.
- **Budget per function:** in time and dollars. Weight it by how hot the function is (profiler data),
  so time goes where the speedup matters.
- **Who escalates the expensive steps:** step 6 can burn an hour and many tokens. Should it be
  automatic, or need a click?

### How the backend choice changes this

- **Kani only:** steps 0–6 all exist (loop contracts are experimental in Kani). One toolchain, one
  harness format, and counterexamples everywhere.
- **Adding Verus:** step 6 becomes stronger, but Verus accepts a restricted Rust subset and needs the
  original expressed as a spec. Many real functions will not be eligible, so the planner needs an
  eligibility check.
- **Adding Lean (Aeneas):** an even narrower subset, and proofs are hard to automate. Research-grade:
  "the AI writes the Lean proof of equivalence" is new territory, but not demo material.

---

## 4. Inputs for real types: derive, constructors, invariants

> Leaning: **derive plus an AI-written validity predicate**, where the predicate is checked by
> establishment and preservation proofs. That one scheme covers "the AI writes invariants", "prove the
> generator matches the constructors", and "a verified discriminator of real vs fake data".

### The direction that matters

Let **Reachable** be the set of values the real program can actually create, and **Gen** the set of
values the harness feeds in.

- **Gen bigger than Reachable (over-approximation):** some inputs are impossible in practice, so we
  may get **false alarms**. Annoying, but **safe**.
- **Gen smaller than Reachable (under-approximation):** some real inputs are never checked, so the
  proof can **miss real bugs**. **Unsafe**, and silent.

So every input scheme must guarantee **Gen ⊇ Reachable**. Being tight (Gen ≈ Reachable) only reduces
false alarms.

### When derive is already exact

If a type has `pub` fields, implements `Default` with public mutation, or is `Deserialize`, then **any
bit pattern is reachable**: callers can just build it. Then `#[derive(kani::Arbitrary)]` is exactly
right, not an over-approximation, and a counterexample "with an invalid state" is a real bug
reachable through deserialization. That is worth telling the user.

### Comparing the schemes

| Scheme | Gen vs Reachable | False alarms | Missed bugs | Cost |
|---|---|---|---|---|
| `derive(Arbitrary)` alone | ⊇ (often much bigger) | Many, for types with invariants | None | Cheap |
| Build through constructors only | ⊆ (constructors alone miss states reached by later mutation) | None | **Yes**, states only reachable via `push`, `remove` etc. | Medium |
| Constructors plus bounded sequences of pub method calls | ⊆, approaching = as the sequence length grows | None | Only beyond the sequence bound | High: every method call is inlined |
| derive + `assume(is_valid(x))`, with `is_valid` checked (below) | ⊇, and tight if `is_valid` is precise | Few | None, **if the checks pass** | Medium |

### Your ideas, fitted into this

**"A constructor we assume is true if it's not in the file":**
- Assuming a constructor we cannot see tells us nothing by itself. We need its *postcondition*:
  what it guarantees about the value it builds.
- So "trusted constructor" really means **trusted postcondition**. That is an unverified assumption,
  and should be recorded as one in the evidence: "assumes `Order::new` ensures
  `items.len() <= 100`".
- It is acceptable when the constructor lives in a dependency we choose to trust, and is ideally
  checked later or elsewhere.

**"The AI proves the generator fits the constructor's spec"**, made precise:
- The AI writes `fn is_valid(&self) -> bool`, the type invariant.
- We prove, with Kani, that:
  1. **Establishment:** every `pub` constructor returns a value with `is_valid() == true`, for all
     constructor arguments (within bounds).
  2. **Preservation:** every `pub` method taking `&mut self` (or returning a new `Self`) keeps
     `is_valid()` true, assuming it held before.
  3. **No bypass:** no `pub` fields, no `Deserialize`, and no `unsafe` construction. Checked
     syntactically; if a bypass exists, see "when derive is already exact" above.
- If 1–3 hold, then **Reachable ⊆ {x : is_valid(x)}** (an inductive invariant over the type's API).
  It is then sound to use `let x: T = kani::any(); kani::assume(x.is_valid());` in the equivalence
  harness.
- What a bad AI-written invariant costs:
  - **Too strong** (excludes real states): establishment or preservation fails. Caught.
  - **Too weak:** more false alarms. Safe, refine it.

**"Derive generates, and a verified function discriminates real from fake data":**
- That discriminator is exactly `is_valid`.
- "Verified" in the important direction is the establishment and preservation proof above: every
  real value passes.
- The other direction (every value that passes is real) is much harder to prove, and **unnecessary**.
  Imprecision there only causes false alarms.
- So the scheme needs a proof only for the direction that matters for safety.

### Practical issues

- **Vacuity:** a contradictory `is_valid` makes every harness pass vacuously. We already guard
  against this with `kani::cover!`. Keep it, and treat a vacuous result as a hard failure.
- **Solver cost:** a complex `assume` predicate (for example "the Vec is sorted") can slow solving.
  Sometimes a **constructive generator** is cheaper: build a sorted Vec by generating non-negative
  gaps and summing them. A constructive generator must then be shown to cover all valid values. That
  is the hard direction, so it should be used only where proven or obvious.
- **Fuzzing needs a different generator.** Rejection sampling with `is_valid` is hopeless for rare
  states (a random length-50 Vec is essentially never sorted), so the fuzzing tier needs constructive
  generators. Generators used only for fuzzing need no proof, because fuzzing is not a proof anyway.
- **Kani has built-in support:** `#[derive(kani::Arbitrary)]` and `#[derive(kani::Invariant)]` with
  per-field `#[safety_constraint(...)]`, available in recent versions. Check the exact API in a spike;
  it may cover much of the plumbing.

---

## 5. Backends: Kani, SMT, Verus, SAW, Lean

### What each one is

- **Kani:** a bounded model checker for Rust (MIR → CBMC → SAT or SMT). It unrolls loops and
  recursion to a bound, needs no specs for equivalence, gives concrete counterexamples, and supports
  stubbing, contracts and experimental loop contracts. It is our current backend.
- **Verus:** yes, a **deductive** verifier for Rust. Code is annotated with `requires`, `ensures`,
  loop `invariant`s and `decreases` clauses, plus ghost `proof` code. Verus never unrolls. It checks
  each function separately with Z3, using the annotations of its callees. It is unbounded, and it
  needs code within its supported Rust subset (with its own spec library, `vstd`). For equivalence,
  the original must be expressed as a `spec fn`, or both versions combined into one relational
  ("product") program, because executable functions cannot be called from specs.
- **SAW + crux-mir (Galois):** symbolic execution of Rust MIR, solved with SMT (Z3, Yices, cvc5,
  Bitwuzla via What4). It is bounded like Kani, but built around **compositional overrides**: prove a
  spec for a callee once, then reuse it. That is the black-box / contract story from section 2,
  first-class. It is used for crypto equivalence proofs. Proofs are driven by scripts (SAWScript or
  Python), and its support for arbitrary Rust is narrower than Kani's.
- **Lean via Aeneas/Charon:** translates (a subset of) Rust into Lean, and you prove theorems
  interactively. Unbounded and the most expressive option, with the narrowest support for real code
  and the most human effort.

### Is a Kani → Verus route sensible?

The appealing version: use Kani for most functions, and route only the ones whose loops make bounded
proofs time out to Verus, where **the AI writes the loop invariants and the relational invariant**.
A relational invariant relates the state of the two versions' loops at matching points. In the
literature these are called coupling invariants.

- **Why it is novel:** LLM-written Verus proofs for single programs are an active research area, with
  modest success rates. LLM-written **relational** invariants, used to prove an optimization
  equivalent, are much less explored. It is exactly the kind of "sick and new" that is hard enough
  to be worth doing.
- **Why it is hard:**
  - The Verus subset excludes much of real Rust.
  - Writing the original as a spec is itself a translation step that must be trusted, or checked.
  - Relational invariants for structurally different loops (insertion sort vs a sorting network) can
    be very hard even for humans.
- **What makes it tractable:** most optimizations keep the loop structure roughly aligned (the same
  iteration with a cheaper body), and that is the case where coupling invariants are simple.

### SAT + SMT: is "add both" free?

No. Today `vlab verify` tries solvers **sequentially**: CaDiCaL first, then the next one only on a
timeout. So adding solvers costs wall time on hard proofs. Racing them in parallel changes the costs
instead:

- **CPU and memory:** each solver runs its own CBMC process with its own copy of the formula, often
  gigabytes for large harnesses. On a 16 GB laptop, racing four of them can swap. In the cloud it
  multiplies cost.
- **Duplicated work:** CBMC's translation step runs again for each solver, unless the formula is
  generated once and handed to several solvers. That is possible with CBMC's own output options, but
  not how Kani runs today.
- **Reproducibility:** the winning solver can vary from run to run. Evidence records must name the
  solver that produced the proof, so a replay can rerun exactly that one.
- **Maintenance:** more binaries to install and pin. The SMT path is less tested in Kani, with more
  edge cases (some features unsupported, counterexample formats).
- **Uncertain integration:** whether Kani exposes CBMC's SMT options cleanly (possibly only through
  `--cbmc-args`) needs a spike.

### Do we need routing?

Probably a simple version, and it gets better with history:

- **Static features:** count of multiply, divide and modulo operations; bit widths (`u128` is a red
  flag); array or memory size; loop bounds; formula size (CBMC can report it before solving).
  Multiplication-heavy harnesses go to Bitwuzla first; bit-twiddling goes to CaDiCaL first.
- **History within a run is very informative:** the same harness gets solved again on every attempt
  with a slightly different candidate. Whichever solver won last time is the best first guess next
  time.
- **Staggered racing:** start the predicted best solver; if it has not answered by T seconds, start
  the next in parallel. This bounds the CPU waste while still hedging.
- **History across runs:** record (features, solver, time) per proof, and later fit a tiny model.
  This is easy to start collecting now, and is useful data either way.

---

## 6. Key problems for a realistic messy-code demo

The demo needs "real-ish messy code" that visibly works. These are the problems between here and
there.

### 6.1 Pick the target file

What a target needs:

- Looks like real application code.
- Has obvious inefficiencies: needless `clone()`s, `String` building in loops, repeated linear scans,
  re-parsing, allocating `Vec`s just to iterate them, `format!` in hot paths.
- Has inputs that can be bounded: short strings, small Vecs.
- The model is unlikely to have memorized the optimal version.

Candidates:

- A log-line or HTTP-header parser.
- An invoice or pricing calculator with discount rules.
- A record validator (IDs, emails, dates).
- A tokenizer.
- Run-length or delta encoding of records.
- An inventory or order matcher.

### 6.2 Relax the input contract

The current contract bans most of what messy code uses. Each relaxation has a Kani cost:

| Feature | Kani cost | Plan |
|---|---|---|
| `Vec<T>` / slices of structs | OK with small bounds | Allow, with `@bound` on lengths |
| `String` / `&str` | UTF-8 validity, char boundaries | Generate ASCII (or bytes plus a validity assumption); bound lengths |
| `impl` blocks, methods, `&mut self` | Receiver becomes an input; compare state after the call | Allow inherent impls; trait impls via the free-function rewrite (section 1) |
| Structs and enums | `derive(Arbitrary)` + validity (section 4) | Allow |
| `format!` / `to_string` / `Display` | Rust's formatting machinery is huge for Kani | Stub or forbid in proofs; compare `String` outputs via fuzzing only, or restrict to simple formatting |
| `HashMap` / `HashSet` | Hashing is SAT-hostile; iteration order is nondeterministic | Avoid in the demo file, or black-box it |
| `Box`, recursion | Unroll to a bound | Allow small depths |
| Floats | Bit-precise but slow; reassociation changes results | Avoid in the demo |
| Traits, generics, `dyn` | Concrete instantiation needed | Allow simple traits at concrete types |

### 6.3 Define "same output" for messy code

- Error *strings*: are messages part of the behavior? Maybe compare only the error variant, by
  choice.
- Order of collection outputs: is a result `Vec` order-sensitive? `HashMap` iteration order?
- `Vec` capacity, allocation counts: not observable; ignore.
- Panics: does panic-with-a-different-message count as the same? Probably yes; any panic is the same.
- Floats: bit-exact, or within a tolerance? Avoid floats in the demo.

These should become explicit, per-run equivalence settings, shown in the UI.

### 6.4 Generalize the harness generator (`vlab gen`)

- Struct and enum inputs via derive, plus `@requires` / `is_valid`.
- Method entry points: `self` and `&mut self` as inputs, and comparison of the post-call `self`.
- String inputs (ASCII, bounded).
- One harness per changed `pub` item, with unchanged callees stubbed (section 2).

### 6.5 Make proofs fit a live demo

- Target well under 2 minutes per proof on an M4, or pre-record the slow parts.
- Small bounds by default (Vec ≤ 4–8, strings ≤ 8–16 bytes) with "full bounds" as an escalation.
- Show evidence levels in the UI, so a timeout becomes a labeled de-escalation rather than a dead end.

### 6.6 Make the benchmark meaningful

- Random structs are unrealistic: string lengths and rule counts drive performance.
- Options: a hand-written realistic input fixture per demo file; the AI writes an input generator
  (it is fine if that is unverified, since benchmarks do not affect correctness); or recorded
  production inputs (product only).

### 6.7 Show mistakes honestly

- Messy code is where models actually slip (off-by-one in manual parsing, dropped edge cases when
  removing clones or reordering checks). That is good for the demo.
- Also test cheaper models on the demo file (the economics argument from LONG_TERM_GOALS.md).

### 6.8 Risks

- Kani may choke on standard-library internals of `String` and `Vec` at moderate bounds. A
  half-day spike on one realistic file would answer this before any design work.
- Messy files produce messy diffs: the UI's diff view and the "what changed" summary need to handle
  100+ line diffs readably.

### Suggested first spike (no commitment)

Write one ~150-line realistic file, such as a log-line parser with structs, `Vec`, `&str` and an
`impl` block. Hand-write its Kani harness with derive and bounds, plus one hand-optimized version.
Measure the proof time, and see what breaks. That answers most of section 6.8, and grounds sections
1–4 in real numbers.
