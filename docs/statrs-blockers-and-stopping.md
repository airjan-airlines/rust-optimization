# statrs: the Hypergeometric blocker, and when to stop a run

Status on 2026-12-30: three proved results are stacked, all bit-exact under their preconditions:
- Mann–Whitney U exact p-value, ×71 on the harness;
- `Hypergeometric::cdf` ×1.96, proved earlier and rescued from a splice bug;
- KS one-sample ×1.50, rescued from the benchmark bug.

Blocker 1 (option A) and blocker 2 below are now fixed in `5c1d8be`, and a 12-round loop
(`work/targets/statrs-loop6.sh`) is running.

---

## Part 1: why `Hypergeometric::cdf` can't be proved yet

### The problem

The independent bound agent wrote this frozen contract (simplified):

```rust
fn cdf(&self, x: u64) -> (r: f64)
    requires
        self.successes <= self.population,
        self.draws <= self.population,
        self.draws + self.successes <= u64::MAX,
    ensures same(r, hg_cdf(self.population, self.successes, self.draws, x))
```

`population`, `successes` and `draws` are **private** fields of a **public** struct. Verus does not
allow that: a public function's `requires` and `ensures` must make sense to any caller, and code
outside the module can't see private fields. Verus stops with *"disallowed: field expression for
an opaque datatype"*. Nobody did anything wrong. The contract is mathematically fine, but Verus
can't state it in that form.

Neither agent was allowed to fix it:
- the prover may not reword a frozen contract;
- making the fields `pub` would change statrs's public API.

So the run reported UNSUITABLE. The prover agent did say that both the original and its
candidate verify once this one problem is removed in a scratch copy.

### A second, smaller blocker

The bound agent also wrote a contract for `Hypergeometric::sf`, but `region.json` only lists
`cdf` as an entry. The check that holds every function to its frozen contract only looks at
entries, so the `sf` contract can never pass. That's a bookkeeping bug in our tool.

### Options for blocker 1

| | Option | What it means | Trust and independence | Effort |
|---|---|---|---|---|
| **A** | **Rewrite private fields into closed spec accessors** *(recommended)* | The harness adds `pub closed spec fn vopt_population(&self) -> u64 { self.population }` (and the same for the other fields) inside the struct's module, then rewrites `self.population` to `self.vopt_population()` in the frozen clauses. Proofs inside the module can see through a `closed` function. | Adds no trust: a closed spec fn is a definition, not an assumption. The contract means exactly what the bound agent wrote. The rewrite is a mechanical change in syntax, done by code and checked like the other erasure steps. | Small, about 1–2 h: a rewrite pass in vlab, a generator for the accessors, a test |
| B | Tell the bound agent to use spec accessors itself | A prompt rule: "for private fields, declare a closed spec accessor in helpers and use it". | Same trust as A, but it relies on the model following the rule. Accessor helpers would have to be allowed to live in the struct's module. | Smaller, but less reliable |
| C | Write the contract against the public getters | statrs already has `population()`, `successes()` and `draws()`. We'd give them specs (`ensures r == self.population`) and write contracts in terms of them. | Fine, but it only works when getters exist, which isn't true for every struct. | Medium |
| D | Make the fields `pub` in the proof copy only | Change visibility just for verification, then restore it. | Changes the program being proved, and the erasure check would have to allow a visibility difference. A worse story. | Small, but questionable |

### Fix for blocker 2

Two options:
- when the bound agent contracts a function that isn't an entry, add it to `entries`, as long
  as the optimizer also changed that function;
- or drop contracts for functions the candidate didn't change.

The first is right if the optimized `sf` changed, which it probably did, since it shares the
summation code. About 30 min.

### A near miss already exists (cheapest win)

In loop 5 round 1 (logged as "no summary" because the summary parser failed), a different
Hypergeometric draft was **proved** at about **×1.96** (worst run ×1.96). That run's contract
evidently avoided the private-field problem. The draft failed only at the very last step: our
splicer couldn't place a **new generic impl block** (`impl<const SLOTS: usize> LnFactorialCache<SLOTS>`)
back into the plain-Rust file. That's a third blocker, and it's purely ours: support for
splicing new `impl` blocks with const generics. Fixing it and re-running finalize on that run's
proved candidate needs **no new agent call**, and may give a second stacked result right away.
(Run `20261230-002009-...-1ipp`. In the same round, KS one-sample was also proved but measured
×1.05 median / ×0.62 worst, which was the measurement bug fixed in `4c6dbb1`.)

### Caveat before advertising a number

The draft measured **×107** (7986 ns → 75 ns). The prover's report says the candidate it got to
verify in the scratch copy was **about ×1.5**, and a later run measured a different Hypergeometric
draft at **×1.96**. The ×107 version may not survive proving as it is. The fast draft probably
replaces term-by-term `exp(ln …)` evaluation with a recurrence, and that changes the rounding.
A bit-exact contract can't accept a change in rounding. An error-bound contract (`|r − ref| ≤ ε`) could.
So expect either about ×1.5–2 bit-exact, or ×100 under a stated error bound. Decide which
claim we want before the run.

**Update:** the error-bound route doesn't work as things stand either. See Part 1b.

---

## Part 1b: unlocking the ×107 draft (black boxes block error bounds)

### Why an error bound can't be proved today

The original computes each term as `exp(lnC(K,i) + lnC(N−K,n−i) − lnC(N,n))`, where every `lnC`
is built from `ln_factorial`. The fast draft avoids almost all of those calls. It walks outward
from the mode with the ratio `pmf(i+1)/pmf(i) = (K−i)(n−i) / ((i+1)(N−K−n+i+1))` and normalizes
at the end (`upper / (lower + upper)`).

Those two compute the same *mathematical* number, but proving it needs facts our model doesn't
have:
- `exp` and `ln` are **uninterpreted** (`fexp(x)` is "some float"). Nothing says
  `exp(a + b) = exp(a) · exp(b)`, or how close `fexp(x)` is to eˣ.
- `ln_factorial` is a **deterministic black box**: equal inputs give equal outputs, and nothing
  more. Nothing says `ln_factorial(n) ≈ ln(n!)`, or that consecutive values differ by `ln(n)`.

So no bound relating the draft's output to the original's (or to the true CDF) can be proved.
Black boxes are exactly what let us prove bit-exact rewrites that *keep* the calls. They can't
justify rewrites that *remove* them.

### What would fix it: real-number specs plus stated accuracy assumptions

Change what the contract is relative to. Instead of "within B of the original's output", use
**"within B of the true hypergeometric CDF"**, and prove the original *and* the draft both meet
it. That requires:

1. **Real-number exp and ln in the model** (spec-only, on `real`): `rexp`, `rln` with the
   identities the proofs need:
   - `rexp(a + b) == rexp(a) * rexp(b)`
   - `rln(rexp(x)) == x`
   - `rln(a * b) == rln(a) + rln(b)` for a, b > 0
   - monotonicity, and `rexp(x) > 0`

   These are axioms about mathematics, not about any implementation: low risk, but they still
   need review. Only a handful are needed (Verus has no transcendental library).
2. **An accuracy assumption per library call**, e.g.
   `|fval(fexp(x)) − rexp(fval(x))| <= C_EXP · U() · rexp(fval(x))` for x in range, and
   `|fval(ln_factorial(n)) − rln(n!)| <= C_LF · U() · rln(n!)`.
   These *are* trusted assumptions about the implementation:
   - `f64::exp` calls the platform libm (Apple libm and glibc are both documented at < 1 ulp,
     but Rust guarantees nothing);
   - statrs's `ln_factorial` is `FCACHE[n].ln()` for n ≤ 170 (a table of n! then one `ln`), and
     `ln_gamma(n + 1)` above that.
3. **Hardware validation of each assumption**, like the IEEE model's: compare against a
   high-precision reference (the `rug`/MPFR crate) on millions of inputs, including every
   n ≤ 170 for `ln_factorial` and dense samples of the ranges actually used. Then state the
   measured worst case with a margin, e.g. C_EXP = 2.
4. **The contract:** `rabs(fval(r) − hg_cdf_real(N, K, n, x)) <= B(N, K, n)`, with a B the
   original provably meets. Per term, an absolute error δ in the exponent's argument becomes
   a relative error of about δ after `exp`, and the lnC values can be large (ln C(1000,500) ≈ 689),
   so B is roughly (terms) × (|lnC| · U() + C_EXP · U()) × (sum of terms). The prover then shows
   the draft's recurrence stays within the same B: each ratio step is a few rounded operations,
   so the error grows linearly with the distance from the mode.

The proof itself is real work: real-arithmetic error analysis over a recurrence plus a sum, far
harder than the bit-exact proofs so far. Plan on an agent run with a large step budget, maybe
with a hand-written lemma library for "products of (1 + δ) factors".

### Cheaper alternatives, in order of cost

| | Option | Speedup | Trust | Effort |
|---|---|---|---|---|
| a | **Keep the proved ×1.96** (bit-exact, cached `ln_factorial` table, already stacked) | ×1.96 | none added | done |
| b | **Partial recurrence that keeps the calls:** compute only the mode term with `exp(lnC…)` exactly as the original does, then use the ratio recurrence, with the contract "within B of the original's terms". This still needs real-number facts about how ratios relate to the `exp` of sums, so it has most of the cost of the full fix. | ~×50–100 | as in the full fix | high |
| c | **The full fix above** (real exp/ln, accuracy assumptions, true-CDF contract) | ~×100 | two to three stated, hardware-validated accuracy assumptions | 1–2 days of tooling, plus a hard proof |
| d | **Report it as "tested, not proved"**: measure the max error of the ×107 draft against MPFR on a large input grid and publish it next to the proved results, clearly labelled | ×107 | none: it's a measurement, not a proof | about 1 h |

### Recommendation

For the post: ship **(a)** as the proved result and optionally mention **(d)** as a teaser ("the
agent also found a ×107 rewrite; it changes rounding, so it needs an accuracy-of-`exp` assumption
to prove, which is next"). Build **(c)** afterwards as a general feature. Real-number
transcendental specs plus validated accuracy assumptions would unlock error-bound proofs for every
function that calls `exp`, `ln`, `ln_gamma` or `erf`, and that covers most of statrs.

Before investing in (c), run (d)'s measurement first. If the ×107 draft's error against the true
CDF is worse than the original's, the contract can't accept it anyway, and the question is
settled cheaply.

---

## Part 2: when to stop a run

### The current rule

`statrs-loop5.sh` stops on:
- 2 rounds in a row with nothing stacked;
- the usage limit;
- a crash;
- less than 10 GB of free disk.

### What actually happened (every statrs target attempt so far)

47 attempts, **1 accepted**. Why the others failed:

| Outcome | Count | What it really was |
|---|---|---|
| UNSUITABLE | 20 | Mostly limits of Verus or our harness: private fields, `&f64` arithmetic (fixed since), float consts (fixed since), no `requires` on a trait method. Some were real "can't be done without changing results". |
| Speed gate | 8 | At least 3 were **measurement bugs**: a stale binary shared between builds, and a "worst of 3 runs" rule that a single noisy run could fail. Both fixed in `4c6dbb1`. |
| Bound agent gave an empty answer | 7 | Infrastructure: API errors or rate limits, no real attempt made |
| Optimizer made no change | 4 | The agent found nothing worth doing. A genuinely dry result. |
| Other (harness timeout, a resume mismatch, an erasure abort) | 7 | Infrastructure |

So **only about 4–8 of 47 outcomes were truly "nothing left to find"**. Most "dry" rounds were dry
because of tool bugs or API problems, not because the crate ran out of opportunities. A
2-dry-rounds rule reads those as diminishing returns, so it stops too early. Two more problems:
- the loop's "already tried" list only covers the current loop, so the survey kept re-picking
  Hypergeometric (8 attempts in total);
- loop5's round 1 counted as dry even though 4 targets ran, because the summary parser failed.

### Options

| | Rule | Pros | Cons |
|---|---|---|---|
| 1 | **Raise N** (stop after 4–5 dry rounds) | One-line change | Still counts infrastructure failures as dry, and costs more usage on rounds that really are dry |
| 2 | **Only real attempts count.** An empty bound-agent answer, an API error, a harness timeout or a resume mismatch is retried once and never counts toward "dry". | Stops only for real reasons | Needs failures sorted into categories (the table above is already that) |
| 3 | **Stop on coverage.** Keep a persistent ledger of every target tried and why it failed, across all runs, and feed it to the survey. Stop when the survey can't propose anything new that isn't already blocked. | Stops when the crate is actually exhausted, and avoids re-picking the same target 8 times | The survey has to be told the reasons, and the ledger needs maintaining |
| 4 | **Blocker backlog.** An UNSUITABLE that names a tool gap (private fields, trait `requires`, ...) goes to a backlog instead of counting as dry. Once a fix lands, those targets are re-queued automatically. | Turns failures into a to-do list, and that's how `&f64` and the consts got fixed | Needs a person (or me) to do the fixes |
| 5 | **Budget only.** Run for X hours or Y agent runs, whatever happens. | Predictable cost | Ignores whether the runs are getting anywhere |

### Recommendation

Use **2 + 3 + 4 together, with a budget cap as a backstop**:
- infrastructure failures retry once and don't count;
- a ledger shared across all runs feeds the survey;
- tool-gap UNSUITABLEs go to a backlog;
- stop when the survey has nothing new and unblocked to propose (coverage), when 4 rounds in a
  row produce zero *real* attempts that succeed, or when the agent-run budget runs out.

All of this is in the loop script and a small ledger JSON, not the core tool. It's about 1–2 h of work.

### Suggested order

1. Let the KS re-run finish (already running).
2. Fix the splicer for new const-generic impl blocks, then finalize the already-proved ×1.96
   Hypergeometric candidate. No agent usage.
3. Fix the Hypergeometric blockers (A, plus the entries fix), then do one targeted Hypergeometric
   run. Decide on bit-exact vs an error bound first.
4. Build the ledger and failure categories into the loop, then run it until it stops on
   coverage.
