"""Frozen float bounds: an independent party fixes the error-bound contract BEFORE the prover runs.

Without this mode the region agent writes the float contracts it later proves, so it could pick
a loose bound that makes its own optimization easy. Here the contract (requires, ensures, helper
spec fns) comes from either
- an independent bound agent: a separate LLM run with its own context, working in a throwaway
  copy of the ORIGINAL crate (it never sees the prover's work), or
- a human (`--float-bound-file spec.json`).
It is stored in the run before the prover starts, and the orchestrator checks that the proved
original carries exactly that contract. The candidate must keep the original's contracts (the
existing boundary check), so the bound cannot change after it was chosen.

Spec format (JSON):
    {"contracts": [{"fn": "sum3", "requires": ["..."], "ensures": ["..."]}],
     "helpers": "pub open spec fn ... { ... }",      // optional, pasted verbatim by the prover
     "rationale": "why this bound"}
"""
from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path
from typing import Optional

from . import ws

MODEL_FILES = ("vopt_ieee64.rs", "vopt_ieee32.rs")

BOUND_TASK = """You choose the CORRECTNESS CONTRACT for float functions of package `{pkg}`.

Functions: {fns}
Another agent (the prover) rewrites code for speed and must PROVE, with Verus, that both the
original and its rewrite satisfy the contracts you write. It cannot change them, and you will
not see its rewrite. You are independent of it: pick the contract a careful user of this code
would want, not one that is convenient for optimizing. A rewrite that does not meet your
contract is rejected, which is the right outcome when it breaks what callers need.

You work in a throwaway copy of the ORIGINAL crate: {repo}. Read the code (and its callers, tests,
docs) to understand how the function is used. Nothing you edit here is kept.

The vocabulary is the IEEE 754 model in {model64} (f64) and {model32} (f32; the same names with a
`32` suffix). Useful names: `fval(x)` exact real value of a finite float, `fin(x)`, `isnan(x)`,
`rabs(r)` absolute value of a real, `U()` = 2^-53 unit roundoff, `MAXF()` largest finite float,
`same(r, E)` bit-exact (fadd/fsub/fmul/fdiv/fsqrt/ffma are the exact IEEE results),
`fsum_seq(xs)` what `xs.iter().sum()` returns (left to right, starting from -0.0),
`ffrom_int(n)` what `n as f64` returns.

Write a contract for each listed function that returns floats or writes floats through `&mut`
(skip the others; their contracts are exact equalities written by the prover):
- `requires`: the input domain (e.g. all inputs finite and small enough not to overflow:
  `fin(a)`, `rabs(fval(a)) <= MAXF() / (8 as real)`). Keep it as wide as callers need; every clause
  is reported as an assumption on callers. Use [] if no precondition is needed.
- `ensures`: what the result must satisfy. Either bit-exact, `same(r, <IEEE expression>)` (then
  only rewrites that keep every bit are allowed), or an error bound
  `rabs(fval(r) - <exact real result>) <= <bound>`, which allows reordering, several accumulators
  and FMA. The ORIGINAL code must satisfy it too, so use a standard error analysis: n-1 rounded
  additions give about (n-1)*U()*sum|x_i|; a product adds U()*|product|. Pick a bound that the
  original meets with a little room, and that is still useful to callers. Name the output the
  way the function's signature will (`r` for the return value). Use real literals like
  `(2 as real)`.
  For slices/Vecs of floats, `same_seq(final(dst)@, E)` is bit-exact per element. Library
  functions (`exp`, `tanh`, `powf`, ...) are black boxes (`fexp(x)`, `ftanh(x)`, ...): nothing is
  known about their values, so state contracts around them, not through them.
  A PURE crate function the code calls and that should stay as it is (e.g. `ln_gamma(x: f64) -> f64`:
  result depends only on scalar arguments) can be used the same way: declare in `helpers`
  `pub uninterp spec fn vopt_box_ln_gamma(x: f64) -> f64;` (for a method `Type::f`: `vopt_box_Type_f`)
  and write its value as `canon(vopt_box_ln_gamma(canon(x)))` (`canon32` for f32; integers as they
  are). Nothing is known about it except that equal inputs give equal outputs; the prover then marks
  that function as a deterministic black box. Prefer this over restating such a function's formula.
  A shape that often fits (a suggestion, not a requirement): when a computed intermediate (a sum)
  feeds code that should stay exact (a sqrt, a division), bound the intermediate and pin the rest:
      exists|s: f32| rabs32(fval32(s) - <exact sum>) <= <bound> && same_seq32(final(dst)@, <rest given s>)
  Every output must be PINNED: each `&mut` slice, ALL of its elements (also those the function
  leaves alone), and the return value. Accepted forms: `same(r, E)`, `same_seq(final(dst)@, E)`,
  `rabs(fval(r) - E) <= B`, or `exists|s: f32| R && <pin given s>` where R is a bound or `same32(s, E)`,
  a conjunction containing one, or `if C {{ R1 }} else {{ R2 }}` with each branch one (not `C ==> R`).
  Provability: Verus cannot show that a `dst.iter_mut().zip(src)` loop leaves the elements past the
  shorter slice unchanged; if callers always pass equal lengths, require that instead of describing
  the tail (`requires src@.len() == dst@.len()`).
- `helpers` (optional): `pub open spec fn` definitions your clauses use (e.g. a sum of |x_i|), and
  `pub uninterp spec fn vopt_box_*` declarations (no body) for deterministic black boxes.
  Only spec code, using the model's names.

BEFORE submitting, write your JSON to a file and run `{check_cmd} <file>`: it checks the JSON and
that every output is pinned, by the exact rule the prover's checker uses. Fix it until it says OK.

Answer by submitting ONLY this JSON (no prose around it):
{{"contracts": [{{"fn": "<name>", "requires": ["..."], "ensures": ["..."]}}],
  "helpers": "...", "rationale": "one paragraph: domain, bound, and why"}}
If none of them has float outputs, submit {{"contracts": [], "rationale": "no float outputs"}}.
"""


def norm(s: str) -> str:
    return re.sub(r"\s+", "", s)


def parse_spec(text: str) -> dict:
    """The JSON object in an agent's submission (tolerates a ```json fence or prose around it)."""
    t = text.strip()
    m = re.search(r"```(?:json)?\s*(\{.*\})\s*```", t, re.S)
    if m:
        t = m.group(1)
    else:
        i, j = t.find("{"), t.rfind("}")
        if i < 0 or j < i:
            raise ValueError("no JSON object in the bound agent's answer")
        t = t[i : j + 1]
    spec = json.loads(t)
    return validate(spec)


def validate(spec: dict) -> dict:
    if not isinstance(spec, dict) or not isinstance(spec.get("contracts"), list):
        raise ValueError("spec must be an object with a `contracts` list")
    for c in spec["contracts"]:
        if not isinstance(c, dict) or not isinstance(c.get("fn"), str):
            raise ValueError("each contract needs a `fn` name")
        for k in ("requires", "ensures"):
            c.setdefault(k, [])
            if not isinstance(c[k], list) or not all(isinstance(x, str) and x.strip() for x in c[k]):
                raise ValueError(f"`{c['fn']}`.{k} must be a list of non-empty strings")
        if not c["ensures"]:
            raise ValueError(f"`{c['fn']}` has no ensures clause")
    h = spec.get("helpers", "")
    if not (isinstance(h, str) or (isinstance(h, list) and all(isinstance(x, str) for x in h))):
        raise ValueError("`helpers` must be a string of Verus code")
    spec.setdefault("helpers", "")
    spec.setdefault("rationale", "")
    return spec


def helper_blocks(spec: dict) -> list[str]:
    h = spec.get("helpers") or []
    return [x for x in ([h] if isinstance(h, str) else h) if x.strip()]


def _strip_harness(view: Path) -> None:
    """The harness is the optimizing agent's code (its input generator hints at what it assumes):
    the bound agent must not see it."""
    for p in view.rglob("*.rs"):
        if "target" in p.parts:
            continue
        s = p.read_text(errors="ignore")
        i = s.find("// ---- vopt harness")
        if i >= 0:
            p.write_text(s[:i].rstrip() + "\n")


def pin_problems(spec: dict, root: Path) -> list[str]:
    """Would region mode accept these contracts as pinning every output? (vlab pin-check over the
    crate's sources; float bounds allowed, as they are for every frozen contract.)"""
    import tempfile

    from ..vlab import vlab

    files = [p for p in Path(root).rglob("*.rs") if "target" not in p.parts and not p.name.startswith("vopt_")]
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(spec, f)
    args = ["pin-check", "--spec", f.name, "--float-tolerance"]
    for p in files:
        args += ["--file", str(p)]
    r = vlab(args)
    return list(r.get("problems") or []) + ([r["error"]] if r.get("error") else [])


def check_file(st: ws.State, path: Path) -> list[str]:
    """`vopt bound-check`: the bound agent checks its answer before submitting."""
    try:
        spec = parse_spec(Path(path).read_text())
    except (ValueError, json.JSONDecodeError) as e:
        return [f"not a valid spec: {e}"]
    view = Path(st.run_dir) / "bound-view"
    return pin_problems(spec, (view if view.exists() else Path(st.repo)) / st.pkg_dir)


def bound_deny_read() -> list[str]:
    """What the bound agent must not see: any candidate, harness, output dump, patch, optimizer
    transcript or log, in this run or any other, and this repo's git history (commit messages
    quote results). It reads the original in bound-view and the tool's own source."""
    from ..paths import ROOT
    from .ws import WORK
    runs = f"{WORK.resolve()}/crate-runs"
    return [f"{runs}/**/{p}" for p in ("cand/**", "repo/**", "final/**", "test-copy/**", "*dump*", "*.traj.json", "region.patch", "summary.json")] + [
        f"{ROOT.resolve()}/runs/**", f"{WORK.resolve()}/targets/**", f"{ROOT.resolve()}/.git/**"]


def run_bound_agent(st: ws.State, model: str, fns: Optional[list] = None, steps: int = 80, effort: str = "high", on_step=lambda e: None, stop=None) -> dict:
    """Ask an independent agent for the contracts of `fns` ([(name, owner)]; default: the target).
    It works in a throwaway copy of the ORIGINAL (no harness, no candidate)."""
    from .agent import run_agent

    view = Path(st.run_dir) / "bound-view"
    subprocess.run(["rsync", "-a", "--delete", "--exclude", "target", f"{st.repo}/", f"{view}/"], check=True)
    _strip_harness(view)
    src = view / st.pkg_dir / "src"
    fns = fns or [(st.target, None)]
    listed = ", ".join(f"`{(o + '::') if o else ''}{n}`" for n, o in fns) + f" (start looking in {st.file})"
    from ..paths import ROOT

    task = BOUND_TASK.format(
        fns=listed, pkg=st.pkg, repo=view,
        model64=src / "vopt_ieee64.rs", model32=src / "vopt_ieee32.rs",
        check_cmd=f"{ROOT}/python/.venv/bin/vopt bound-check {st.run_dir}",
    )
    out = {"model": model}
    for attempt in range(2):
        r = run_agent(task, view, model=model, effort=effort, step_limit=steps, wall_s=3600, cmd_timeout_s=600,
                      on_step=on_step, stop=stop, trajectory=Path(st.run_dir) / f"bound-agent{'' if attempt == 0 else '-retry'}.traj.json",
                      deny_read=bound_deny_read())
        out["agent" if attempt == 0 else "retry"] = {k: r.get(k) for k in ("exit_status", "steps", "seconds", "error")}
        answer = r.get("submission") or ""
        try:
            spec = parse_spec(answer)
        except (ValueError, json.JSONDecodeError) as e:
            problems = [f"not a valid spec: {e}"]
            spec = None
        else:
            problems = pin_problems(spec, view / st.pkg_dir)
        if not problems:
            out["spec"] = spec
            out.pop("error", None)
            return out
        out["error"] = "the bound agent's contract was rejected: " + "; ".join(problems) + f"; answer: {answer[:800]}"
        # one more try, told exactly what was wrong (a contract the checker rejects stops the whole run)
        task = task + ("\n\nYOUR PREVIOUS ANSWER WAS REJECTED:\n" + "\n".join(problems) + "\nPrevious answer:\n" + answer[:4000]
                       + "\nFix it (run the check command) and submit again.")
    return out


def load_file(path: Path) -> dict:
    return validate(json.loads(Path(path).read_text()))


def _model_names(st: ws.State) -> set[str]:
    names: set[str] = set()
    for f in MODEL_FILES:
        p = Path(ws.__file__).with_name(f.replace("vopt_", ""))
        if p.exists():
            names |= set(re.findall(r"\b(?:fn|const)\s+([A-Za-z_]\w*)", p.read_text()))
    return names


def _helper_names(spec: dict) -> set[str]:
    return set(re.findall(r"\bfn\s+([A-Za-z_]\w*)", "\n".join(helper_blocks(spec))))


def check(st: ws.State, spec: dict, lifted_contracts: list[dict], repo: Optional[Path] = None) -> list[str]:
    """Problems if the lifted ORIGINAL does not carry exactly the frozen contract."""
    repo = Path(repo or st.repo)
    problems: list[str] = []
    by_fn = {c["fn"]: c.get("spec", {}) for c in lifted_contracts}
    for c in spec["contracts"]:
        fn = c["fn"]
        sp = by_fn.get(fn) or by_fn.get(fn.rsplit("::", 1)[-1])
        if sp is None:
            problems.append(f"`{fn}` has a frozen contract, so it must be a lifted entry function")
            continue
        have_req = {norm(x) for x in sp.get("requires", [])}
        want_req = {norm(x) for x in c["requires"]}
        if have_req != want_req:
            extra = [x for x in sp.get("requires", []) if norm(x) not in want_req]
            missing = [x for x in c["requires"] if norm(x) not in have_req]
            problems.append(f"`{fn}`: requires must be exactly the frozen ones" + (f"; added: {extra}" if extra else "") + (f"; missing: {missing}" if missing else ""))
        have_ens = {norm(x) for x in sp.get("ensures", [])}
        for e in c["ensures"]:
            if norm(e) not in have_ens:
                problems.append(f"`{fn}`: frozen ensures clause missing or changed: `{e}`")
    texts = {p: p.read_text(errors="ignore") for p in (repo / st.pkg_dir).rglob("*.rs")
             if "target" not in p.parts and p.name not in MODEL_FILES and p.name not in ws.TRUSTED}
    target_text = norm((repo / st.file).read_text(errors="ignore")) if (repo / st.file).exists() else ""
    for h in helper_blocks(spec):
        if norm(h) not in target_text:
            problems.append(f"the frozen helper spec fns must appear verbatim in {st.file} (inside its `verus!` block): {h.strip()[:120]}")
    # nothing may redefine a name the frozen contract relies on (a local `fn U()` would shadow the model's)
    used = set()
    for c in spec["contracts"]:
        for x in c["requires"] + c["ensures"]:
            used |= set(re.findall(r"[A-Za-z_]\w*", x))
    used |= set(re.findall(r"[A-Za-z_]\w*", "\n".join(helper_blocks(spec))))
    helpers = _helper_names(spec)
    guarded = (used & _model_names(st)) | helpers
    for name in sorted(guarded):
        defs = sum(len(re.findall(rf"\b(?:fn|const|static)\s+{name}\b", t)) for t in texts.values())
        renames = sum(len(re.findall(rf"\bas\s+{name}\b", t)) for t in texts.values())
        allowed = 1 if name in helpers else 0
        if defs > allowed or renames:
            problems.append(f"`{name}` is used by the frozen contract, so the crate must not (re)define or import another `{name}`")
    return problems


def describe(spec: dict) -> str:
    """Text for the prover's task."""
    lines = []
    for c in spec["contracts"]:
        lines.append(f"  fn `{c['fn']}`:")
        lines.append("    requires" + ("" if c["requires"] else " (none)"))
        lines += [f"        {x}," for x in c["requires"]]
        lines.append("    ensures")
        lines += [f"        {x}," for x in c["ensures"]]
    for h in helper_blocks(spec):
        lines.append("  helper spec fns (paste VERBATIM inside the `verus!` block of the target's file):")
        lines += ["    " + l for l in h.strip().splitlines()]
    return "\n".join(lines)
