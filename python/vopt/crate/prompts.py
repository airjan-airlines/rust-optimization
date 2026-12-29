"""Prompts for crate mode."""
from __future__ import annotations

import json

from ..paths import PROMPTS
from ..prompts import verus_reference
from .ws import std_spec_names

GUIDE = PROMPTS / "verus_guide.md"
VSTD_INDEX = PROMPTS / "vstd_index.md"

SUPPORT = """- Supported (tested on this Verus/vstd version): integer and bit ops, casts, u128, wrapping_*/
  checked_*/saturating_*/rotate_*/count_ones/leading_zeros, `while`/`loop`, `for i in 0..n`, AND
  iterator `for` loops and adapters: `for x in iter: a.iter()`, `.iter_mut()`, `.zip()`,
  `.enumerate()`, `.map(closure)`, `.filter(closure)`, `.rev()`, `.skip()`, `.take()`,
  `.chunks()`, `.fold(init, closure)`, `.sum()` (needs a no-overflow fact), `.collect()`.
  In an iterator loop the ghost name before `:` gives the position: `for (x, y) in it: a.iter().zip(b.iter())
  invariant s == spec_f(a@, b@, it.index@ as int)`. Closures can carry specs:
  `|x: u8| -> (y: u16) ensures y == 2 * x { (x as u16) * 2 }`. Also: structs, enums, match,
  `Option`/`?`, generic fns over traits whose methods have specs (`fn score(&self) -> (r: u32)
  ensures r == self.spec_score();`), `dyn Trait` calls to such methods, `&str`/`String` basics
  (`as_bytes`, `len`, `push`, `push_str`, `chars`), HashMap/BTreeMap get/insert/remove, slice
  `copy_from_slice`/`swap`/`reverse`/`sort_unstable`/`split_at`/`get`/`first`/`last`, Vec
  push/pop/with_capacity, exec recursion (with `decreases`), MaybeUninit new/assume_init.
- NOT supported (no vstd spec; the call is rejected): `.windows()`, `.chunks_exact()`,
  `.step_by()`, integer `.pow()`, `i64::rem_euclid` (but see reviewed std specs), `/` and `%` by a
  `NonZero`, `println!`/`format!`/any I/O.
- Supported but you learn nothing about the value: atomic `load`/`fetch_*` results (another thread
  may change them) unless the atomic trace model is used.
- Floats (f64, f32) are supported through the crate's IEEE 754 model (`vopt_ieee64`/`vopt_ieee32`):
  the same operations in the same order are provably equal (up to NaN payloads), casts and
  `.sum()` are modeled, and library calls (`sqrt`, `exp`, `ln`, ...) in code that stays the same
  are black boxes (equal inputs give equal outputs). Reordering float math needs an error-bound
  contract, available only when the run allows float tolerance. `is_nan`/`is_finite`/
  `is_infinite`/`is_sign_*`/`to_bits` and the constants `INFINITY`, `NEG_INFINITY`, `NAN`, `MAX`,
  `MIN`, `MIN_POSITIVE`, `EPSILON` and the `f64::consts`/`f32::consts` values (`PI`, `E`, `LN_2`,
  `SQRT_2`, ...) are modeled.
- Arithmetic on a float reference (`t.1 / y` with `t.1: &f64`, `acc + val` with `val: &f64`): vstd
  has no spec for it. In verus! code write the reference operand as `crate::vopt_ieee64::vopt_deref_f64(t.1)`
  (`vopt_deref_f32` for f32); the erasure check counts `vopt_deref_f64(e) op y` as `e op y` (that is
  how std defines it). Only as an operand of + - * / % (binary, unary minus, `op=`).
- Float limit: contracts over a generic `T: IntoIterator` (no sequence view; target the slice or
  scalar function it calls instead).
"""

VERUS_FACTS = """Verus facts that matter here:
- Inside `verus!`, exec code may only call functions Verus knows: other fns inside `verus!`, or
  std/core functions vstd has specs for. Constants, structs and enums the code uses must also be
  inside `verus!` (wrap their original definitions in place; that does not change them).
- `use vstd::prelude::*;` must appear in the module before its first `verus! {` (spec operators and
  the `verus!` macro come from it).
{support}- Arithmetic in exec code is checked for overflow/underflow: either prove it cannot happen (with
  invariants/asserts) or the code must use wrapping ops already. Array/slice indexing is checked
  in bounds. Shifts by >= the bit width are errors.
- Bit-level facts: `assert(x & 0xff == x % 256) by (bit_vector);` (bit_vector asserts must state
  every needed fact about their variables inside the assertion, with `requires` in `by (bit_vector)
  requires ...` when needed). Nonlinear facts: `by (nonlinear_arith)`.
- A spec may simply mirror the code (a recursive spec fn computing what the loop computes is fine);
  what matters is that it determines every output exactly.
""".replace("{support}", SUPPORT)

LIFT_TASK = """You are preparing ONE function of a real crate for verified optimization with Verus.

Crate (scratch copy): {repo}
Package: `{pkg}` (directory `{pkg_dir}`)
Target: `{target}` in `{file}`

## Goal
1. LIFT: in `{file}`, wrap the target (and the crate-local items it needs: consts, helper fns,
   types) in `verus! {{ ... }}` blocks IN PLACE and add Verus specs and proofs, so Verus proves it.
2. IDENTITY CANDIDATE: right after the target, in the same `verus!` block (and the same impl block
   for a method), add a copy of the target, renamed `vopt_{short}`, with exactly the same signature
   (except the name), the same ensures and the same proof, between these two lines:
       // vopt:candidate:begin
       ...the copy...
       // vopt:candidate:end
   (The optimizer will later replace what is between the markers.)
3. HARNESS: the end of `{file}` has a test-only module `vopt_harness`. Between the lines
   `// vopt:harness:begin` and `// vopt:harness:end` define:
       type VoptIn = ...;   // Clone + Debug: everything one call needs (for a method: the receiver too)
       type VoptOut = ...;  // PartialEq + Debug: every output (return value, and the final state of
                            // anything passed by &mut, e.g. relevant fields of a mutated self)
       fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn
           // realistic = true: inputs like the crate's real workload (sizes, value ranges) for the
           //   benchmark; false: adversarial/edge inputs for the differential test (empty, max,
           //   odd lengths, extreme values). Must only produce inputs the function accepts in the
           //   crate (look at its callers), and must be cheap.
       fn vopt_pre(x: &VoptIn) -> bool           // the target's `requires` as plain Rust
                                                 // (`true` when it has none); vopt_gen must
                                                 // only produce inputs where it holds
       fn vopt_orig(x: &mut VoptIn) -> VoptOut   // calls `{target}`
       fn vopt_cand(x: &mut VoptIn) -> VoptOut   // identical, but calls the `vopt_{short}` version
   VoptRng has next_u64(), below(n), edgy_u64(), bytes(n). The module has `use super::*;`. If the
   target is in another module than the harness, use its full path.

## Check
Run `{check}` after edits. It prints one line per stage (spec, erasure, verus, equiv) and the
first errors. You are done when every stage is OK. Keep fixing until then. Fast inner loop:
`{check} --only verus` or `--only erasure`.

## Methods
To lift a method without verifying the rest of its impl, move it (unchanged) into its own
`verus! {{ impl Type {{ ... }} }}` block next to the original impl (same generics and where
clauses); splitting an inherent impl does not change the code. The struct/enum the method uses
must then be known to Verus: wrap its definition in `verus! {{ }}` in place (unchanged), or if
that is impossible (fields of unsupported types) the target is UNSUITABLE.

## Hard rules (machine-checked)
- The executable code must stay EXACTLY as it is: rustc's expansion of the whole package with ghost
  code erased is compared item by item with the original. Only add annotations: `ensures` on
  signatures, `invariant`/`decreases` on loops, `proof {{ }}` blocks, `assert(...)`, ghost/tracked
  variables, and new spec/proof fns. Do not reorder, rename, simplify or "fix" code. Attributes and
  visibility of exec items must not change (spec/proof fns you add may be `pub`/`pub(crate)` as needed).
- {requires_rule}
- The target must have a named return value whose
  `ensures` pins every output: `-> (r: T) ensures r == spec_{short}(args)`; for a `&mut` parameter or
  `&mut self`, a clause `*p == ...` / `self == ...` in terms of `old(..)` values.
- Banned anywhere in verus! blocks: assume, admit, assume_specification, external_body, external,
  verifier::external*, uninterp, axiom, and any `cfg`/`cfg_attr` (the proof would only cover this
  machine's target arch and features). A target that needs cfg'd items is UNSUITABLE.
- New exec items may only be named `vopt_*`. Do not touch other files unless the target needs an
  item from them wrapped (same rules there).
- If the target cannot be lifted without changing its code (it calls something in the NOT
  supported list below, or its outputs depend on float math or atomic loads), STOP EARLY and submit
  `UNSUITABLE: <reason>`. Iterator chains, closures and trait-generic code ARE supported: lift them
  as they are. Do not spend many steps on a hopeless target.

## Reviewed std specs
The crate has a module `vopt_std_specs` with reviewed specs for std functions vstd lacks:
{std_specs}. You may call these from verified code (read their requires in
{std_specs_file}). You may NOT add specs there or anywhere else.

## Reference
Verus guide: {guide}  (read it first; it is short)
vstd specs/lemmas index: {index}  (grep it, it is large)

{facts}

When all stages pass, submit `OK` plus a two-line summary of the spec.
"""

SURVEY_TASK = """Find functions in the Rust package `{pkg}` (directory `{pkg_dir}` of the repository at
{repo}) that are good targets for a *verified* performance optimization.

Each target will be (1) wrapped in Verus `verus! {{ }}` WITHOUT changing a single token of its code,
given a spec, and proved; then (2) rewritten for speed, with Verus proving the new version returns
exactly the same outputs for every input. So a good target is:

1. HOT: plausibly on a performance-critical path (called per element/sample/byte/vector, inside
   loops, in codecs, scoring, hashing, bit manipulation, (de)serialization, DSP inner loops). Check
   its callers with rg.
2. LIFTABLE AS IS: its code (and every crate-local fn it calls) uses only what the Supported list
   below allows (integer/bit math, loops, iterator chains such as `zip`/`map`/`fold`/`enumerate`,
   closures, trait-generic code, slices, Vec, Option, simple structs/enums, float math). NOT:
   anything in the NOT supported list, outputs that depend on atomic loads, raw pointers, SIMD
   intrinsics, I/O, and NO `#[cfg(...)]` anywhere in the target or its callees (the proof would
   only cover this machine's target arch/features).

{support}
3. SELF-CONTAINED: few callees, all crate-local and also liftable.
4. HAS HEADROOM (most important): strongly prefer functions with LOOPS whose work can be cut
   substantially (per-bit or per-byte loops that word-level tricks can replace, linear searches,
   repeated recomputation, O(n) work that has a closed form). Straight-line functions of a few
   operations almost never improve measurably. Other signs of headroom: naive loops, per-bit work, repeated computation, branches that could be
   branchless, data-dependent shifts, small table lookups that could be computed, or the reverse.
   Tiny one-line functions the compiler already optimizes perfectly are poor targets.
5. TOTAL: works for every input of its types without panicking, or its panics are part of its
   behavior{requires_note}.
{mode_note}{float_note}
Look at the actual code (rg, sed -n). Free functions and inherent methods are both fine.
An empty array ends the whole run: if nothing fits perfectly, still return the best candidates.
{extra}
Submit a JSON array (best first, at most {n} entries), nothing else:
[{{"file": "path/relative/to/repo.rs", "fn": "name or Type::method", "why_hot": "...",
   "liftable": "why its code fits the rules", "idea": "the optimization you expect"}}]
"""

CAND_SYSTEM = """You are a performance engineer who also writes machine-checked proofs in Verus. You
optimize one function inside a real Rust crate. The original function (the "target") is already
lifted into Verus: it has a spec (`ensures`) that pins every output, and Verus proves it. You write
`vopt_<name>`, a faster version with the SAME signature (apart from the name) and the SAME
requires/ensures, plus the proof. If Verus proves it, your version returns exactly what the original
returns for every input. The orchestrator then replaces the original's body with yours (ghost code
erased).

Every version is checked in this order:
1. Guard: no assume/admit/external/uninterp, identical signature and ensures, only new items named
   `vopt_*` (helpers) or spec/proof fns; executable code outside your region is untouched.
2. Differential test (cargo test --release): ~20,000 inputs, original vs yours. A mismatch shows you
   the input.
3. Benchmark (interleaved, median of 15 rounds) on realistic inputs. It must beat the current best
   by the required margin.
4. Verus. If it fails you get the errors and a few rounds to fix the proof.

What you write replaces the region between `// vopt:candidate:begin` and `// vopt:candidate:end`,
which sits inside the target's `verus!` block (inside the impl block if the target is a method). It
must contain `vopt_<name>` and may contain helper exec fns named `vopt_*`, spec fns and lemmas
(proof fns) with new names (prefix them `vopt_` too). Use the spec fns the lift defined; do not
redefine them. Write the proof together with the code from the start.

The optimized code will ship as plain Rust in the crate, compiled for the machine it runs on now
(aarch64, Apple M-series) with the crate's normal release profile. Ideas that work: removing
redundant work, branchless arithmetic, wider words (process 8 bytes as a u64), lookup tables (as
`const` arrays inside verus! with a proof that relates entries to the spec, e.g. by computing the
table with a const-evaluable spec, or by asserting entries with `by (compute)`), loop unrolling,
strength reduction, early exits, better bit tricks (leading_zeros, count_ones, rotate_left), and
hoisting invariant computation. `unsafe`, SIMD intrinsics and raw pointers are not allowed.

Write code a maintainer would merge: at most about 3x the original's executable lines + 40 (a
longer candidate is rejected). Tables go in `const` arrays, not spelled-out match arms.

How to work: one clear idea per attempt, built on the current best. Read the history; never repeat
an idea that failed for the same reason. When a test found a failing input, explain the cause in
"response_to_feedback" and fix it. Put only the region's text in "code" (no markdown fences).

""" + VERUS_FACTS + """
The rest of this message is reference material: a Verus guide and an index of vstd lemmas and specs.

"""


def cand_system() -> str:
    return CAND_SYSTEM + verus_reference()


CAND_SCHEMA = {
    "type": "object",
    "additionalProperties": False,
    "required": ["observation", "strategy", "response_to_feedback", "risk", "code"],
    "properties": {
        "observation": {"type": "string", "description": "What you see in the target that could be faster, and why."},
        "strategy": {"type": "string", "description": "One sentence: the single optimization idea of this attempt."},
        "response_to_feedback": {"type": "string", "description": "How this attempt answers the last failure, or empty."},
        "risk": {"type": "string", "enum": ["low", "medium", "high"]},
        "code": {"type": "string", "description": "The text between the candidate markers: vopt_<name>, its proof, helpers. No fences."},
    },
}


def cand_user(ctx: dict) -> str:
    hist = ctx["history"]
    lines = [
        f"Crate package `{ctx['pkg']}`, file `{ctx['file']}`, target `{ctx['target']}` -> write `{ctx['cand']}`.",
        f"Required speedup per accepted step: {ctx['min_gain']}% over the current best.",
        "",
        "## The target's verus! blocks (lifted original with its spec and helpers)",
        ctx["verus_context"],
        "",
        "## Surrounding code (plain Rust, for context; callers and types)",
        ctx["surroundings"],
        "",
        "## Benchmark inputs (the harness generator)",
        ctx["harness"],
        "",
        f"## Current best (the region between the markers), {ctx['best_desc']}",
        ctx["best_code"],
    ]
    if hist:
        lines += ["", "## History (oldest first)"]
        for h in hist[-8:]:
            lines.append(f"- attempt {h['attempt']}: {h['strategy']} -> {h['outcome']}")
            if h.get("detail"):
                lines.append("  " + h["detail"][:1500].replace("\n", "\n  "))
    if ctx.get("repair"):
        r = ctx["repair"]
        lines += [
            "",
            f"## REPAIR (round {r['round']} of {r['max']}): your last version passed the tests"
            + (f" and was {r['speed']}" if r.get("speed") else "")
            + ", but Verus did not prove it. Keep the code's idea; fix the proof (or the code if a check is a real bug).",
            "Your last version:",
            r["code"],
            "Verus said:",
            r["errors"][:7000],
        ]
    if ctx.get("fix"):
        f = ctx["fix"]
        lines += ["", f"## FIX: your last version failed at {f['stage']}:", f["detail"][:7000], "Your last version:", f["code"]]
    lines += ["", "Reply with JSON: observation, strategy, response_to_feedback, risk, code."]
    return "\n".join(lines)


SURVEY_REGION = """
REGION MODE: the optimizer is not limited to the target. It may rewrite the target AND anything
it calls, add helpers, and change data flow between functions; the proof is at the boundary (every
changed function that unchanged code can call keeps its contract). So a target is a STARTING POINT:
prefer entry points whose whole call tree has headroom (work repeated across calls, recomputed
constants or tables, allocations, passes that can be fused, an O(n) or O(n^2) loop with a better
algorithm), not just one tight leaf function. The "few callees" rule (3) does not apply.
"""
SURVEY_FLOAT = """
FLOAT TOLERANCE IS ON: float outputs may differ from the original within an error bound that an
independent agent fixes from the original code and that both versions are proved against. So float
code is a GOOD target: sums and reductions (several accumulators, pairwise sums), polynomial and
series evaluation (Horner, Estrin, fewer terms only if the bound allows), reassociation, `mul_add`,
hoisting repeated `ln`/`exp`/`sqrt` work out of loops, cached constants. Prefer code where a real
user of a statistics/numeric library spends time (pdf/cdf/sampling called per element, summary
statistics over slices, special functions inside other functions).
"""


def survey_task(st, n: int, extra: str = "", region: bool = False) -> str:
    return SURVEY_TASK.format(
        pkg=st.pkg, pkg_dir=st.pkg_dir, repo=st.repo, n=n, extra=extra, support=SUPPORT,
        requires_note=(" (a `requires` is allowed only if it holds at every real call site)" if getattr(st, "allow_requires", False) else " (the lift cannot add preconditions)"),
        mode_note=SURVEY_REGION if region else "",
        float_note=SURVEY_FLOAT if getattr(st, "float_tolerance", False) else "",
    )


NO_REQUIRES = "The target must have NO `requires` (its callers are outside Verus)."
ALLOW_REQUIRES = (
    "The target may have a `requires` ONLY if it is needed and true at every real call site (look at the "
    "callers: e.g. sizes that are bounded by construction, so arithmetic cannot overflow). Keep it as weak "
    "as possible; the result is reported as proved UNDER this precondition, and callers are not checked. "
    "Mirror it exactly in `vopt_pre`. Prefer no `requires` when the function is total."
)


def lift_task(st, check: str) -> str:
    return LIFT_TASK.format(
        requires_rule=ALLOW_REQUIRES if getattr(st, "allow_requires", False) else NO_REQUIRES,
        repo=st.repo,
        pkg=st.pkg,
        pkg_dir=st.pkg_dir,
        target=st.target,
        short=st.short,
        file=st.file,
        check=check,
        guide=GUIDE,
        index=VSTD_INDEX,
        facts=VERUS_FACTS,
        std_specs=", ".join(f"`{n}`" for n in std_spec_names()) or "(none)",
        std_specs_file=f"{st.repo}/{st.pkg_dir}/src/vopt_std_specs.rs",
    )


def parse_json_array(text: str) -> list:
    i, j = text.find("["), text.rfind("]")
    if i < 0 or j < i:
        return []
    try:
        v = json.loads(text[i : j + 1])
        return v if isinstance(v, list) else []
    except json.JSONDecodeError:
        return []


FLOAT_EXACT = """- Float outputs of observable functions must be pinned exactly (`same(r, ...)`): only the valid
  rewrites above are possible."""
FLOAT_TOL = """- The user allowed ERROR-BOUND contracts for float outputs: `rabs(fval(r) - E) <= B`, with E the
  exact real-number result (e.g. `fval(a) * fval(b) + fval(c)`) and B a bound. The ORIGINAL must be
  proved within B too, and the bound is frozen with the contract; the result is listed for review,
  so keep B as tight as the original allows (e.g. `n * U() * sum_abs` for a sum of n terms).
  This unlocks the rewrites listed as not valid (reassociation, several accumulators, SIMD-style
  reordering, `mul_add`). Error lemmas: `lemma_rnd_err(r)` (|rnd(r) - r| <= U()|r| + ETA()),
  `lemma_rnd_err_add(x, y)` (no ETA for sums), `lemma_add/sub/mul/div/fma(x, y, o)` (finite, no
  overflow), `lemma_rnd_mono`, `lemma_consts`. Real-number steps need `by (nonlinear_arith)` with the
  facts listed in `requires`; keep the inputs bounded (e.g. `rabs(fval(x)) <= MAXF() / 1024`) so
  nothing overflows. TwoSum (`ax_two_sum`) gives error-free sums for compensated summation.
  When the changed part (e.g. a sum) feeds code that stays the same (a sqrt, a division, a
  library call), a useful contract shape (not required) is: the intermediate is within a bound,
  the rest is exact given it:
      exists|s: f32| rabs32(fval32(s) - sum_sq(src@)) <= B && same_seq32(final(dst)@, rest(src@, s))
  where `rest` is a spec function computing the unchanged remainder from `s`."""

REGION_TASK = """You are optimizing real Rust code for speed, with every change PROVED equivalent by Verus.
You may change any code in the package: several functions, new private helpers, private types.

Repository: two copies of package `{pkg}` (directory `{pkg_dir}`):
- ORIGINAL: {orig}   (you add specs and proofs here; its executable code must not change)
- CANDIDATE: {cand}  (created when the lift check first passes; you optimize here)
Starting point: `{target}` in `{file}`. {idea}

## How the proof works
Verus proves each function against its contract (`requires`/`ensures`). Equivalence comes from
proving the ORIGINAL code and the CANDIDATE code against the SAME contracts:
- After your edit, the tool finds which functions changed, and which of those unchanged code can
  observe: `pub` functions, trait methods, and functions called (by name) from unchanged code.
- Each of those OBSERVABLE changed functions must have a contract in the ORIGINAL copy that pins
  every output (`-> (r: T) ensures r == spec_f(args)`; for `&mut x` / `&mut self`:
  `final(x) == ...` / `final(self) == ...` in terms of `old(..)`), proved on the original code;
  the CANDIDATE must keep exactly that signature, requires and ensures, and Verus must prove it.
- Changed functions that only changed code calls need no contract of their own beyond what Verus
  needs to prove their callers (an `ensures` describing their result).
- Prove at the lowest point you can: if you rewrite three helpers but the topmost one still
  computes the same result, only that one needs a contract.

## Steps
1. LIFT (in ORIGINAL). Read the code around `{target}`, decide what you will change, and wrap
   those functions and the observable ones in `verus! {{ }}` IN PLACE (also the consts, structs
   and helpers they need), with specs and proofs. Do not change a single executable token.
   Fill in the harness at the end of `{harness_file}`, between `// vopt:harness:begin` and
   `// vopt:harness:end`:
       type VoptIn = ...;   // Clone + Debug: everything one call of the workload needs
       type VoptOut = ...;  // Debug: every observable result (return values, final state)
       fn vopt_pre(x: &VoptIn) -> bool                       // inputs the code accepts
       fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn
           // realistic=true: like real use (sizes, value ranges), for the benchmark;
           // false: edge cases (empty, max, odd sizes). Only inputs real callers can produce.
       fn vopt_run(x: &mut VoptIn) -> VoptOut               // calls the code through its public API
   Run `{check} --phase lift` until it prints ALL LIFT STAGES OK. That creates the CANDIDATE.
2. OPTIMIZE (in CANDIDATE). Make ONE optimization at a time. Change several functions only when
   the optimization needs them changed together (an algorithm or data-layout change), not
   unrelated tweaks. Run `{check} --phase opt`: it shows the changed and observable functions,
   proves the candidate, compares outputs with the original on the harness inputs, and measures
   the speedup. Keep a change only if it is proved and faster; otherwise revert it
   (`cp {orig}/<file> {cand}/<file>` restores a file). Then try the next idea on top.
3. If the check says an observable function has no contract: go back to ORIGINAL, lift it
   (contract proved on the original code), rerun the lift check (your candidate edits are kept),
   copy the same contract into the CANDIDATE, and continue.

## Code with atomics (concurrency): the same-atomic-trace model
Atomics are supported, but a plain atomic call tells Verus nothing about the value. Inside
`verus!`, route every atomic operation on the path you change through the trusted wrappers in
`crate::vopt_atomic` (read {atomic_file}); a direct `x.load(o)` / `x.store(..)` / `fetch_*` /
`compare_exchange*` inside verus! is rejected, and fences are not supported:
    use crate::vopt_atomic::*;           // traits VoptAtomic / VoptAtomicInt, Trace, ev, AOp, resp, atom_id, ord_id
    let h = self.hits.vopt_load(Ordering::Relaxed, Tracked(t));
    self.total.vopt_fetch_add(d, Ordering::Relaxed, Tracked(t));
    self.hits.vopt_store(h.wrapping_add(1), Ordering::Release, Tracked(t));
Each wrapper appends one event `ev(atom_id(&x), AOp::Store, ord_id(o), ord_id(o), value as int, 0)`
to the ghost trace `t` and returns `resp::<T>(history so far)` (an unknown value). These erase
to the plain calls, so the original's code is unchanged.
A function that does atomic operations is split, in BOTH copies, into a shim and a traced copy
(next to each other, same impl block, same parameter names):
    pub fn record(&self, x: u32) -> (r: u32)
        ensures r == resp::<u32>(Seq::<AEvent>::empty()) /* or the spec of its result */,
    {{
        let tracked mut tr = Trace::new();
        self.record_vopt_traced(x, Tracked(&mut tr))
    }}
    fn record_vopt_traced(&self, x: u32, Tracked(t): Tracked<&mut Trace>) -> (r: u32)
        ensures
            final(t).vopt_events() == spec_record_events(self, x, old(t).vopt_events()),
            r == resp::<u32>(old(t).vopt_events()),
    {{ ... the original body, with wrapper calls ... }}
`spec_record_events` (a spec fn you write in the ORIGINAL) lists the events the original appends:
    open spec fn spec_record_events(c: &Counter, x: u32, h0: Seq<AEvent>) -> Seq<AEvent> {{
        let h1 = h0.push(ev(atom_id(&c.hits), AOp::Load, ord_id(Ordering::Relaxed), ord_id(Ordering::Relaxed), 0, 0));
        ... /* later values use resp::<u32>(h0), resp::<u32>(h1), ... */
    }}
The shim's whole body must be exactly those two statements; `Trace::new()` is allowed nowhere else.
Helpers called from a traced fn take `Tracked(t): Tracked<&mut Trace>` and pass it on. The
traced copy's contract is frozen like an observable fn's: the candidate must perform the SAME
atomic operations, in the SAME order, with the same arguments and orderings, and compute the
same results from the same responses. Everything between atomic operations may change freely.
Black boxes cannot be combined with traces. After the patch, the crate's tests run many times
(stress) as a safety net.

## Code with floats (f64, f32): the IEEE 754 model
Verus alone knows nothing about float arithmetic. `crate::vopt_ieee64` (read {ieee_file}; trusted,
validated against the hardware) gives every f64 operation its exact IEEE 754 meaning:
    use crate::vopt_ieee64::*;
    broadcast use group_ieee64;   // + - * / == < <= > >= `as` casts, x.sqrt(), x.mul_add(y, z), x.abs()
Write `vopt_fneg(x)` for `-x` (Verus cannot verify unary minus on floats; it erases back to `-x`).
f32: `crate::vopt_ieee32` ({ieee32_file}) is the same model with every name suffixed `32`
(`group_ieee32`, `fval32`, `same32`, `fadd32`, `U32()` = 2^-24, `lemma_mul_half32`, `vopt_fneg32`, ...),
plus `group_ieee32_casts` for `f32 as f64` (exact) and `f64 as f32` (rounded).
- Values: `fval(x)` is the exact real value of a finite float; `fin(x)`, `isnan(x)`, `isinf(x)`, `neg(x)`
  (sign bit). `rnd(r)` is round-to-nearest-even of a real. `U()` = 2^-53, `MAXF()` = largest float.
- Exact contracts: `fadd/fsub/fmul/fdiv/fsqrt/ffma` are THE IEEE results; `same(a, b)` means identical
  bits or both NaN (Rust leaves NaN bits unspecified). Pin a float output with
      ensures same(r, fadd(fmul(a, b), c))
  With `broadcast use group_ieee64;` this proves automatically when the body computes the same
  expression (nested expressions included). For a rewrite, call the rule's lemma, e.g.
  `proof {{ lemma_mul_half(fadd(a, b)); }} (a + b) * 0.5`. Rules: `lemma_mul_half` (x*0.5 = x/2.0),
  `lemma_mul_two` (x*2.0 = x+x), `lemma_mul_one`, `lemma_sub_neg` (x-y = x+(-y)), `lemma_add_neg_zero`,
  `lemma_add_comm`, `lemma_mul_comm`, `lemma_same_trans`. Values: `lemma_fadd_val(x, y)` etc. give
  `fval(fadd(x, y)) == rnd(fval(x) + fval(y))` when finite and in range; `lemma_rnd_err_add(x, y)`
  bounds the rounding error.
- Slices / Vecs of floats: `same_seq(final(dst)@, E)` (`same` for every element).
- `n as f64` for an integer n is exactly `ffrom_int(n as int)` (automatic with the group).
- Iterator `.sum()` of floats is Rust's own definition, `fold(-0.0, |a, b| a + b)`:
  `xs.iter().sum::<f64>()` gives `same(s, fsum_seq(xs@))`. Lemmas: `lemma_fsum_empty`,
  `lemma_fsum_push(s, x)` (fsum_seq(s.push(x)) == fadd(fsum_seq(s), x)), `lemma_fsum_last`,
  `lemma_fsum_same` (item-wise `same` sequences have equal sums). Through `.map(closure)`, give the
  closure an ensures (allowed in the ORIGINAL: erased, only its type annotations remain, and they
  are accepted when they are exactly the types rustc infers there):
      let sum2 = src.iter().map(|&v: &f32| -> (r: f32) ensures same32(r, fmul32(v, v)) {{ v * v }}).sum::<f32>();
  To relate the sum to `src@`, the items of the map are `IteratorSpec::remaining(&m)` (import
  `vstd::std_specs::iter::IteratorSpec`); each has `IteratorSpec::produces(&m)[k]`, so the closure's
  ensures holds for it; then `lemma_fsum_same32(remaining, src@.map_values(|v: f32| fmul32(v, v)))`.
  If the original chains it in one expression, state the facts in `proof` blocks around it with
  ghost lets (`let ghost before = src@;`), not by splitting the executable expression.
- `for (d, s) in it: dst.iter_mut().zip(src.iter()) invariant ...` (the `it:` name is ghost): before
  the loop `let ghost dfin = final(dst)@; let ghost a0 = alpha@;` (loop patterns can shadow names,
  and `dst` cannot be mentioned while borrowed), `broadcast use vstd::std_specs::iter::group_iter_axioms;`,
  and invariants like
      forall|k: int| #![auto] 0 <= k < it.index() ==> same32(*final(it.seq()[k].0), <value written at k>),
      forall|k: int| #![auto] 0 <= k < it.seq().len() ==> *final(it.seq()[k].0) == dfin[k] && *it.seq()[k].1 == src@[k],
      it.seq().len() == vstd::math::min(d0.len() as int, src@.len() as int),
  Verus CANNOT prove that elements a zip never reaches (beyond the shorter slice) keep their value;
  a contract needs `requires` equal lengths for that (only if the frozen contract has them).
- Library functions (`exp`, `ln`, `sin`, `tanh`, `powf`, `powi`, `floor`, `round`, ... ; not `hypot`,
  `copysign`) are BLACK BOXES: `x.exp()` gives `fexp(x)` (`fln`, `ftanh`, `fpowi(x, n)`, ...), and
  nothing is known about its value. So keep these calls on the same inputs as the original
  (`same(r, fexp(fadd(a, b)))` proves after `a + b -> b + a`); a change that alters or replaces
  them cannot be proved. `x.max(y)` / `x.min(y)` are exact (`res_max`, `res_min`).
- Exact rewrites that ARE valid: reusing a computed value, `x * 2.0 <-> x + x`, `x / 2^k <-> x * 2^-k`,
  `x - y <-> x + (-y)`, `x * 1.0 -> x`, `x + (-0.0) -> x`, operand swaps (`a + b <-> b + a`), int
  sums below 2^53 converted once. Prove them from `res_add/res_mul/...` (section 3 of the file),
  `lemma_rnd_repr`, `lemma_rnd_double`, `lemma_rnd_int`, `lemma_sterbenz`, `lemma_fval_sign`, `lemma_same_by`.
- NOT valid (they change results): reassociating `(a+b)+c`, distributing, `x / c -> x * (1/c)` unless c
  is a power of two, `a*b + c -> mul_add`, `x + 0.0 -> x` (wrong for -0.0), `x * 0.0 -> 0.0` (NaN, inf),
  `x - x -> 0.0`, reordering a sum, splitting a sum into several accumulators.
{float_tolerance_rule}
{frozen_rule}

## Rules (the check enforces them)
- ORIGINAL: only specs, proofs and `verus!` wrappers may be added; its erased code must be identical.
- Contracts of observable functions and every spec fn they use: identical in both copies.
- Tests, benchmarks (`tests/`, `benches/`, `#[cfg(test)]` code) and the harness are read-only in
  the CANDIDATE.
- No change to the crate's public API: no new or removed `pub` items, no changed `pub` signatures,
  no changed public types or consts.
- Private types may change layout (fields, representation). Then their contracts must be in terms
  of a view: in the ORIGINAL give the type `impl View for T {{ type V = (..); closed spec fn view(&self) -> (..) {{ (self.a, self.b) }} }}`
  (a tuple of exactly its fields, or `*self`), write contracts with `@` (`final(self)@ == ...`,
  `r == self@.0`); in the CANDIDATE redefine `view` for the new layout so it maps to the same
  abstract value. Every method of that type becomes part of the check.
- A `@` pin on a type whose layout did not change needs a lossless view (`*self` or the tuple of
  all its fields).
- Banned in verus! blocks: assume, admit, assume_specification, external, uninterp, axiom, cfg.
  Exception (black box): a crate function Verus cannot handle may be marked
  `#[verifier::external_body]` in the ORIGINAL with NO requires/ensures; it must stay byte-identical,
  and nothing it returns can be proved, so outputs must not depend on it.
  Exception (deterministic black box, preferred when the optimized code calls the function on the
  same values as the original): an unchanged PURE crate function with scalar parameters and a scalar
  result, e.g. `ln_gamma(x: f64) -> f64`, may be marked in the ORIGINAL as
      #[verifier::external_body]
      pub fn ln_gamma(x: f64) -> (r: f64)
          ensures crate::vopt_ieee64::canon(r) == crate::vopt_ieee64::canon(vopt_box_ln_gamma(crate::vopt_ieee64::canon(x)))
      {{ ..its code, unchanged.. }}
  with `pub uninterp spec fn vopt_box_ln_gamma(x: f64) -> f64;` declared once (it may already be in
  the frozen helpers; for a method `Type::f` the name is `vopt_box_Type_f`; `canon32` for f32, no
  `canon` on integers). Proofs then know exactly one thing: equal inputs give equal outputs (NaNs
  counted equal), like library calls. The check refuses it unless the function (and everything it
  calls) depends only on its arguments: no statics that can change, no `&mut`, no I/O, time or
  randomness, no `self`, no generics, and nothing that tells NaNs apart (`to_bits`, `copysign`, ...).
- No `unsafe`, no SIMD intrinsics, no new dependencies.
- {requires_rule}

## Reviewed std specs
Module `vopt_std_specs` has reviewed specs for std functions vstd lacks: {std_specs}
(read {std_specs_file}). You may call them; you may NOT add specs.

## Reference
Verus guide: {guide}  (read it first)
vstd specs/lemmas index: {index}  (grep it; it is large)

{facts}

## Finish
Submit one of:
- `DONE: <what you changed, the speedup the check reported>` (leave the CANDIDATE at your best
  proved version; the orchestrator re-runs every check);
- `NO_IMPROVEMENT: <what you tried>`;
- `UNSUITABLE: <reason>` early if the code cannot be lifted (e.g. outputs depend on floats or
  atomic loads, or it calls unsupported std functions on every path).
"""


FROZEN = """
## FROZEN CONTRACT (chosen by {source} before you started; you cannot change it)
{contract}
- Lift these functions as entries with EXACTLY these `requires` (no more, no fewer) and with every
  `ensures` clause above, character for character (spacing may differ). You may add further
  `ensures` clauses. Paste the helper spec fns verbatim. Do not define or import anything else with
  the names these clauses use (the check rejects it).
- The ORIGINAL must be proved to satisfy this contract first. If it cannot (the bound is too tight
  for the original code), say so and submit UNSUITABLE with the reason; do not work around it.
- Rationale given for this contract: {rationale}
"""


DRAFT_TASK = """You are optimizing real Rust code for speed. This is PHASE 1 of 2: write the fastest
correct code. Proofs come in phase 2.

Repository: two copies of package `{pkg}` (directory `{pkg_dir}`):
- ORIGINAL: {orig}   (read-only, except the harness below)
- CANDIDATE: {cand}  (a plain copy; you optimize here)
Starting point: `{target}` in `{file}`. {idea}
You may change any code in the CANDIDATE: several functions, new private helpers, private types.

What happens next: the tool finds which functions you changed and which of those unchanged code
can observe (`pub` functions, trait methods, functions called from unchanged code). An
independent agent, which never sees your code, then writes a contract for each of those from the
ORIGINAL code alone (for floats: an input domain and an error bound, or bit-exact), and the
contract is frozen. In phase 2 you must prove, with Verus, that both the original and your code
meet it.

So: make the optimizations that fit the domain. For float code that includes reordering sums,
several accumulators, `mul_add`, reassociation and SIMD-style restructuring: error bounds can be
proved, so do not hold back for bit-exactness. Keep the result something a careful user would
call correct. Prefer changes you could prove: keep the set of changed observable functions
small, and keep the code structured so the proof can follow it.

Steps:
1. Fill in the harness at the end of `{harness_file}` in the ORIGINAL, between
   `// vopt:harness:begin` and `// vopt:harness:end`:
       type VoptIn = ...;   // Clone + Debug: everything one call of the workload needs
       type VoptOut = ...;  // Debug: every observable result (return values, final state)
       fn vopt_pre(x: &VoptIn) -> bool                       // inputs the code accepts
       fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn
           // realistic=true: like real use (sizes, value ranges), for the benchmark;
           // false: edge cases. Only inputs real callers can produce.
       fn vopt_run(x: &mut VoptIn) -> VoptOut               // calls the code through its public API
   The check copies it into the CANDIDATE.
2. Optimize in the CANDIDATE, one idea at a time. Run `{check} --phase draft`: it checks the
   ORIGINAL is unchanged, shows the changed and observable functions, compares outputs on the
   harness inputs (differences are expected for float reordering; anything else must match) and
   measures the speedup. Keep a change only if it is faster and correct.

Rules: no change to the crate's public API (no new or removed `pub` items, no changed `pub`
signatures); tests, benchmarks and the harness are read-only in the CANDIDATE; do not write
Verus specs yet.

Submit a short summary: what you changed, why it is faster, the measured speedup, and how you
would prove it. If nothing worthwhile is possible, submit `UNSUITABLE: <reason>`.
"""

PROVE_AFTER = """
This is PHASE 2. The CANDIDATE already contains your optimized code from phase 1 (it exists
before the lift check; the lift check keeps it). Lift the ORIGINAL with the frozen contracts,
then wrap the CANDIDATE's changed code in `verus!` with the SAME contracts and prove it. You may
still adjust the candidate's code. If the opt check says an observable function has no contract
from the bound agent (you touched a new one), run `vopt region-bound {run_dir}`: the bound agent
writes and freezes its contract (contracts already frozen never change; asking again does not
re-roll them).
"""


def draft_task(st, check_cmd: str, cand: str, harness_file: str, idea: str = "") -> str:
    return DRAFT_TASK.format(pkg=st.pkg, pkg_dir=st.pkg_dir, orig=st.repo, cand=cand, target=st.target, file=st.file,
                             idea=f"Survey idea: {idea}" if idea else "", harness_file=harness_file, check=check_cmd)


def _frozen_rule(st) -> str:
    from .bounds import describe
    from .region import info

    fb = (info(st).get("frozenBounds") or {}) if getattr(st, "run_dir", None) else {}
    spec = fb.get("spec") or {}
    if not spec.get("contracts"):
        if fb and info(st).get("boundOrder") == "optimize-first":
            return PROVE_AFTER.format(run_dir=st.run_dir) + "No float contracts were needed: pin outputs exactly as usual.\n"
        return ""
    text = FROZEN.format(source=fb.get("source", "?"), contract=describe(spec), rationale=spec.get("rationale") or "(none)")
    if info(st).get("boundOrder") == "optimize-first":
        text += PROVE_AFTER.format(run_dir=st.run_dir)
    return text


def region_task(st, check_cmd: str, cand: str, harness_file: str, idea: str = "") -> str:
    return REGION_TASK.format(
        pkg=st.pkg,
        pkg_dir=st.pkg_dir,
        orig=st.repo,
        cand=cand,
        target=st.target,
        file=st.file,
        idea=f"Survey idea: {idea}" if idea else "",
        harness_file=harness_file,
        check=check_cmd,
        requires_rule=ALLOW_REQUIRES if st.allow_requires else NO_REQUIRES,
        std_specs=", ".join(std_spec_names()) or "(none)",
        std_specs_file=st.path(st.pkg_dir) / "src" / "vopt_std_specs.rs",
        atomic_file=st.path(st.pkg_dir) / "src" / "vopt_atomic.rs",
        ieee_file=st.path(st.pkg_dir) / "src" / "vopt_ieee64.rs",
        ieee32_file=st.path(st.pkg_dir) / "src" / "vopt_ieee32.rs",
        float_tolerance_rule=FLOAT_TOL if getattr(st, "float_tolerance", False) else FLOAT_EXACT,
        frozen_rule=_frozen_rule(st),
        guide=GUIDE,
        index=VSTD_INDEX,
        facts=VERUS_FACTS,
    )
