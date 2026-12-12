"""Feeds hand-written candidates in order, as if an LLM had proposed them. Used to test the
pipeline without an API key."""
from __future__ import annotations

import re
import time
from pathlib import Path

from .base import ProposeContext, Proposer


def _header(code: str) -> str:
    return " ".join(re.sub(r"^//!\s?", "", l) for l in code.split("\n") if l.startswith("//!")).strip()


class ScriptedProposer(Proposer):
    name = "scripted"
    model = "scripted (hand-written candidates)"

    def __init__(self, files: list[Path]):
        self.files = files

    @staticmethod
    def for_corpus_case(case_dir: Path, prover: str = "kani") -> "ScriptedProposer":
        """known_bad files first (to exercise feedback), then known_good."""
        if prover == "verus":
            case_dir = case_dir / "verus"
        ls = lambda d: sorted(p for p in d.glob("*.rs")) if d.exists() else []  # noqa: E731
        return ScriptedProposer([*ls(case_dir / "known_bad"), *ls(case_dir / "known_good")])

    def propose(self, ctx: ProposeContext) -> dict:
        if not self.files:
            raise RuntimeError("scripted proposer has no candidate files")
        f = self.files[(ctx.attempt - 1) % len(self.files)]
        code = f.read_text()
        h = _header(code) or "Hand-written candidate."
        bad = "BUG:" in h
        thinking = (
            f"Reading the current best version and {len(ctx.history)} earlier attempt(s). "
            f"Trying candidate {f.name}. {'(scripted: this one is known to be wrong)' if bad else ''}"
        )
        for i in range(0, len(thinking), 24):
            ctx.on_thinking(thinking[i : i + 24])
            time.sleep(0.015)
        last = ctx.history[-1] if ctx.history else None
        if last and last.get("counterexample"):
            resp = f"Previous attempt failed at {last.get('failedStage')} on input {last['counterexample']['input']}."
        elif last:
            resp = f"Previous attempt: {last['reason']}"
        else:
            resp = ""
        return {
            "observation": re.sub(r"BUG:.*?(\.|$)", "", h).strip() or h,
            "strategy": "Scripted candidate: " + f.stem.replace("_", " "),
            "changes": [h.split(". ")[0]],
            "edge_cases_considered": ["empty input", "maximum values"],
            "response_to_feedback": resp,
            "confidence": "medium" if bad else "high",
            "code": code,
        }
