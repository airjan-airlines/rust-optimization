"""Prompts for crate mode."""
from __future__ import annotations

import json

from ..paths import PROMPTS
from ..prompts import verus_reference
from .ws import std_spec_names

GUIDE = PROMPTS / "verus_guide.md"
VSTD_INDEX = PROMPTS / "vstd_index.md"

VERUS_FACTS = """Verus facts that matter here:
- Inside `verus!`, exec code may only call functions Verus knows: other fns inside `verus!`, or
  std/core functions vstd has specs for. Constants, structs and enums the code uses must also be
  inside `verus!` (wrap their original definitions in place; that does not change them).
- `use vstd::prelude::*;` must appear in the module before its first `verus! {` (spec operators and
  the `verus!` macro come from it).
- Supported: integer and bit ops (`&`, `|`, `^`, `<<`, `>>`, `!`), casts, `while` and
  `for i in 0..n` loops (with `invariant` and `decreases`), arrays, slices and Vec indexing,
  `.len()`, structs and enums, match, `if`, early return.
- NOT supported in verified code: iterator adapters (`.iter().zip()`, `.map()`, `.fold()`, `.sum()`),
  closures, floating point arithmetic in specs, trait objects, formatting/printing, most `String` APIs.
- Arithmetic in exec code is checked for overflow/underflow: either prove it cannot happen (with
  invariants/asserts) or the code must use wrapping ops already. Array/slice indexing is checked
  in bounds. Shifts by >= the bit width are errors.
- Bit-level facts: `assert(x & 0xff == x % 256) by (bit_vector);` (bit_vector asserts must state
  every needed fact about their variables inside the assertion, with `requires` in `by (bit_vector)
  requires ...` when needed). Nonlinear facts: `by (nonlinear_arith)`.
- A spec may simply mirror the code (a recursive spec fn computing what the loop computes is fine);
  what matters is that it determines every output exactly.
"""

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
- If the target cannot be lifted without changing its code (it uses iterator adapters, closures,
  float math, trait objects, unsupported std calls, ...), STOP EARLY and submit
  `UNSUITABLE: <reason>`. Do not spend many steps on a hopeless target.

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
2. LIFTABLE AS IS: its code (and every crate-local fn it calls) uses only integer/bit arithmetic,
   casts, `if`/`match`, `while` or `for i in a..b` loops, arrays/slices/Vec indexing, simple structs.
   NOT: iterator adapters (`zip`, `map`, `fold`, `sum`, `enumerate` chains), closures, floating point
   math, generics over traits, trait objects, String/formatting, I/O, atomics, raw pointers, SIMD
   intrinsics, recursion without an obvious measure, and NO `#[cfg(...)]` anywhere in the target
   or its callees (the proof would only cover this machine's target arch/features).
3. SELF-CONTAINED: few callees, all crate-local and also liftable.
4. HAS HEADROOM (most important): strongly prefer functions with LOOPS whose work can be cut
   substantially (per-bit or per-byte loops that word-level tricks can replace, linear searches,
   repeated recomputation, O(n) work that has a closed form). Straight-line functions of a few
   operations almost never improve measurably. Other signs of headroom: naive loops, per-bit work, repeated computation, branches that could be
   branchless, data-dependent shifts, small table lookups that could be computed, or the reverse.
   Tiny one-line functions the compiler already optimizes perfectly are poor targets.
5. TOTAL: works for every input of its types without panicking, or its panics are part of its
   behavior (the lift cannot add preconditions).

Look at the actual code (rg, sed -n). Free functions and inherent methods are both fine.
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


def survey_task(st, n: int, extra: str = "") -> str:
    return SURVEY_TASK.format(pkg=st.pkg, pkg_dir=st.pkg_dir, repo=st.repo, n=n, extra=extra)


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
