"""The event contract shared with the web UI (mirror of shared/events.ts).

Events are plain dicts so they serialize straight to JSONL. `REQUIRED_KEYS` lists the keys
each event type must carry; tests check Python-produced runs against it and against runs
recorded by the original TypeScript orchestrator, so the UI can replay both.
"""
from __future__ import annotations

from typing import Literal

Stage = Literal["llm", "guard", "compile", "proptest", "bench", "kani", "verus", "lift"]
Decision = Literal["accept", "retry", "reject_slower", "give_up"]
Outcome = Literal["improved", "no_improvement", "setup_failed", "contract_failed", "stopped", "error"]

REQUIRED_KEYS: dict[str, set[str]] = {
    "run_started": {"runId", "source", "options", "versions"},
    "contract_result": {"ok", "entries", "violations"},
    "workspace_result": {"ok"},
    "setup_started": {"fns"},
    "setup_result": {"ok", "refSanity"},
    "attempt_started": {"attempt"},
    "llm_thinking_delta": {"attempt", "text"},
    "llm_proposal": {"attempt", "proposal", "diff", "diffVsPrev", "prevCode"},
    "stage_started": {"attempt", "stage"},
    "stage_log": {"attempt", "stage", "line"},
    "stage_result": {"attempt", "stage", "ok", "ms", "detail"},
    "decision": {"attempt", "action", "reason"},
    "run_finished": {"summary"},
}

PROPOSAL_KEYS = ["observation", "strategy", "changes", "edge_cases_considered", "response_to_feedback", "confidence", "code"]

SUMMARY_KEYS = {"outcome", "reason", "attempts", "accepted", "counterexamplesCaught", "perFn", "durationMs"}


def check_event(e: dict) -> list[str]:
    """Problems with one event (empty list when it matches the contract)."""
    t = e.get("t")
    if t not in REQUIRED_KEYS:
        return [f"unknown event type {t!r}"]
    missing = REQUIRED_KEYS[t] - e.keys()
    probs = [f"{t}: missing {sorted(missing)}"] if missing else []
    if t == "run_finished":
        m = SUMMARY_KEYS - e["summary"].keys()
        if m:
            probs.append(f"run_finished.summary: missing {sorted(m)}")
    if t == "llm_proposal":
        m = set(PROPOSAL_KEYS) - e["proposal"].keys()
        if m:
            probs.append(f"llm_proposal.proposal: missing {sorted(m)}")
    return probs
