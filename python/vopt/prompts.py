"""Prompt builders (port of orchestrator/src/prompt.ts).

Each turn gets: the reference, the contracts, the frozen types, the current best and its
numbers, every earlier attempt with its verdict and counterexample, and the rules.
"""
from __future__ import annotations

from functools import lru_cache
from typing import Optional

from ._prompt_text import BOLD_STYLE, LIFT_SYSTEM_PROMPT, PROPOSAL_SCHEMA, SYSTEM_PROMPT, VERUS_SYSTEM_PROMPT
from .paths import PROMPTS

__all__ = [
    "PROPOSAL_SCHEMA",
    "system_prompt",
    "user_prompt",
    "verus_system_prompt",
    "verus_user_prompt",
    "verus_repair_prompt",
    "lift_system_prompt",
    "lift_user_prompt",
]


def system_prompt(style: Optional[str] = None) -> str:
    return SYSTEM_PROMPT + BOLD_STYLE if style == "bold" else SYSTEM_PROMPT


def _fix(x: float, n: int) -> str:
    return f"{x:.{n}f}"


def fmt_bench(b: Optional[list]) -> str:
    if not b:
        return "(not benchmarked yet: the current best IS the reference)"
    return "\n".join(f"- {x['fn']}: reference {_fix(x['refNs'], 2)} ns/call, best {_fix(x['candNs'], 2)} ns/call" for x in b)


def fmt_entry(e: dict) -> str:
    parts = [f"- `{e['signature']}`"]
    b = list(e.get("bounds", {}).items())
    if b:
        parts.append("  bounds: " + ", ".join(f"{k}.len() in 0..={v}" for k, v in b))
    if e.get("requires"):
        parts.append("  requires: " + " && ".join(e["requires"]))
    parts.append(f"  loop bound (@unwind): {e.get('unwind')} iterations per loop")
    return "\n".join(parts)


def _verdict_line(a: dict) -> str:
    return f"verdict: {a['verdict']}" + (f" (failed at: {a['failedStage']})" if a.get("failedStage") else "")


def fmt_attempt(a: dict) -> str:
    lines = [f"### Attempt {a['attempt']}: {a.get('strategy') or '(no strategy)'}", _verdict_line(a), f"reason: {a['reason']}"]
    if a.get("edgeCases"):
        lines.append("edge cases it listed: " + "; ".join(a["edgeCases"]))
    c = a.get("counterexample")
    if c:
        lines.append(
            f"counterexample:\n  input:    {c['input']}\n  expected: {c['expected']}  (reference)\n"
            f"  got:      {c['got']}  (attempt {a['attempt']})\n  failed property: {c['failedProperty']}"
        )
    if a.get("feedback"):
        lines.append(f"details:\n{a['feedback']}")
    return "\n".join(lines)


def _rust(code: str) -> str:
    return f"```rust\n{code.strip()}\n```"


def user_prompt(p: dict) -> str:
    hist = p["history"]
    last = hist[-1] if hist else None
    sections = [
        f"# Attempt {p['attempt']} of {p['maxAttempts']}",
        f"Required: a changed function at least {p['minGainPct']}% faster than the current best; no changed function more than {p['maxRegressPct']}% slower.",
        "## Entry points (frozen signatures)\n" + "\n".join(fmt_entry(e) for e in p["entries"]),
        "## Frozen types (types.rs, imported for you; do not redefine)\n" + _rust(p["frozenTypes"].strip() or "// (none)"),
        "## Reference module (the specification; annotations are in the doc comments)\n" + _rust(p["reference"]),
        (
            f"## Current best\nThe reference itself (nothing accepted yet).\n{fmt_bench(p['bestBench'])}"
            if p["bestAttempt"] is None
            else f"## Current best (accepted at attempt {p['bestAttempt']}; proved equivalent)\n{fmt_bench(p['bestBench'])}\n{_rust(p['bestCode'])}"
        ),
        ("## History (oldest first)\n" + "\n\n".join(fmt_attempt(a) for a in hist)) if hist else "## History\nThis is the first attempt.",
    ]
    if last and last["verdict"] != "accept" and last.get("code"):
        sections.append(f"## Your previous attempt's code (attempt {last['attempt']}, {last['verdict']})\n{_rust(last['code'])}")
    if last and last.get("counterexample"):
        sections.append("Fix the failure above first: the counterexample input must now produce exactly the reference's output. Then make it fast.")
    elif last and last["verdict"] == "reject_slower":
        sections.append("The last attempt was correct but not fast enough. Try a different idea that removes more work.")
    else:
        sections.append("Propose your optimization.")
    return "\n\n".join(sections)


# ---------------------------------------------------------------- Verus mode


def _read_prompt(name: str) -> str:
    try:
        return (PROMPTS / name).read_text()
    except OSError:
        return ""


@lru_cache(maxsize=1)
def verus_reference() -> str:
    """The Verus guide plus the vstd signature index (static, so the API can cache it)."""
    return f"{_read_prompt('verus_guide.md')}\n\n{_read_prompt('vstd_index.md')}"


def verus_system_prompt(style: Optional[str] = None) -> str:
    bold = BOLD_STYLE.replace("a Kani proof", "a Verus proof") if style == "bold" else ""
    return VERUS_SYSTEM_PROMPT + bold + "\n\n" + verus_reference()


def lift_system_prompt() -> str:
    return LIFT_SYSTEM_PROMPT + verus_reference()


def fmt_verus(d: Optional[dict]) -> str:
    if not d:
        return "(no Verus output)"
    failing = f"; failing: {', '.join(d['failedFns'])}" if d.get("failedFns") else ""
    head = f"Verus verdict: {d['verdict']} ({d.get('verified', 0)} verified, {d.get('errors', 0)} errors{failing})"
    msgs = "\n\n".join(m["text"] for m in d.get("messages", [])) if d.get("messages") else (d.get("raw") or "")[-4000:]
    return f"{head}\n{msgs}"[:12000]


def fmt_violations(v: Optional[list]) -> str:
    return "\n".join(f"- line {x['line']} [{x['rule']}]: {x['msg']}" for x in (v or []))


def fmt_verus_attempt(a: dict) -> str:
    lines = [f"### Attempt {a['attempt']}: {a.get('strategy') or '(no strategy)'}", _verdict_line(a), f"reason: {a['reason']}"]
    c = a.get("counterexample")
    if c:
        lines.append(f"counterexample:\n  input:    {c['input']}\n  expected: {c['expected']}  (original)\n  got:      {c['got']}")
    if a.get("feedback"):
        lines.append(f"details:\n{a['feedback'][:6000]}")
    return "\n".join(lines)


def verus_user_prompt(p: dict) -> str:
    hist = p["history"]
    last = hist[-1] if hist else None
    v = p["verus"]
    spec_lines = []
    for e in p["entries"]:
        s = v["specs"].get(e["name"])
        if s:
            spec_lines.append(
                f"- `{e['name']}` (PROVED entry): keep signature `{s['sig']}`\n"
                f"  requires: {', '.join(s['requires']) if s['requires'] else '(none)'}\n"
                f"  ensures:  {', '.join(s['ensures'])}"
            )
        else:
            spec_lines.append(f"- `{e['name']}` (TESTED ONLY: the reference has no proof; keep it plain Rust or prove it, tests decide)")
    sections = [
        f"# Attempt {p['attempt']} of {p['maxAttempts']}",
        f"Required: a changed function at least {p['minGainPct']}% faster than the current best; no changed function more than {p['maxRegressPct']}% slower.",
        "## Entry points and their contracts (copy requires/ensures verbatim)\n" + "\n".join(spec_lines),
        "## Frozen types (types.rs, imported for you; do not redefine)\n" + _rust(p["frozenTypes"].strip() or "// (none)"),
        "## Original module (ground truth for tests and benchmarks)\n" + _rust(p["reference"]),
        "## Lifted reference (the original plus specs and proofs; its pub spec fns and lemmas are in scope for you)\n" + _rust(v["vref"]),
        (
            f"## Current best\nThe lifted reference itself (nothing accepted yet).\n{fmt_bench(p['bestBench'])}"
            if p["bestAttempt"] is None
            else f"## Current best (accepted at attempt {p['bestAttempt']}; verified)\n{fmt_bench(p['bestBench'])}\n{_rust(p['bestCode'])}"
        ),
        ("## History (oldest first)\n" + "\n\n".join(fmt_verus_attempt(a) for a in hist)) if hist else "## History\nThis is the first attempt.",
    ]
    if last and last["verdict"] != "accept" and last.get("code"):
        sections.append(f"## Your previous attempt's code (attempt {last['attempt']}, {last['verdict']})\n{_rust(last['code'])}")
    if last and last.get("counterexample"):
        sections.append("Fix the failure above first: the failing input must produce exactly the original's output. Then make it fast, with its proof.")
    elif last and last["verdict"] == "reject_slower":
        sections.append("The last attempt was correct but not fast enough. Try a different idea that removes more work, with its proof.")
    else:
        sections.append("Propose your optimization with its Verus proof.")
    return "\n\n".join(sections)


def verus_repair_prompt(p: dict, r: dict) -> str:
    base = verus_user_prompt(p)
    if r.get("violations"):
        problem = f"The guardrails rejected the repaired version:\n{fmt_violations(r['violations'])}"
    elif r.get("compile"):
        problem = f"The repaired version did not compile:\n{r['compile'][:6000]}"
    else:
        problem = fmt_verus(r.get("detail"))
    return f"""{base}

# PROOF REPAIR, round {r['round']} of {r['maxRounds']}
Your code for this attempt already passed the differential tests and the benchmark. Only the proof is
missing. Keep the executable code the same (changing it reruns tests and the benchmark; only do it if the
code cannot be proved as written) and fix the annotations: invariants, decreases, asserts, lemmas.

## Your candidate
{_rust(r['code'])}

## What failed
{problem}

Return the whole fixed module in "code". In "response_to_feedback", name each error and how you fixed it."""


def lift_user_prompt(p: dict) -> str:
    sections = [
        f"# Lift the reference into Verus (round {p['round']} of {p['maxRounds']})",
        "Entry points: " + ", ".join(f"`{e['signature']}`" for e in p["entries"]),
        "## Frozen types (types.rs, imported for you as `use crate::types::*;`; do not redefine)\n" + _rust(p["frozenTypes"].strip() or "// (none)"),
        "## Original module (keep every executable token exactly)\n" + _rust(p["reference"]),
    ]
    prev = p.get("previous")
    if prev:
        problem = f"Rejected by the checks:\n{fmt_violations(prev['violations'])}" if prev.get("violations") else fmt_verus(prev.get("detail"))
        sections.append(
            f"## Your previous version\n{_rust(prev['code'])}\n\n## What failed\n{problem}\n\n"
            "Fix it. If one function resists, move it outside verus! (tested only) rather than giving up on the others."
        )
    else:
        sections.append("Write the lifted reference.")
    return "\n\n".join(sections)
