"""Proposers produce candidate code (and lifted references) for a run."""
from __future__ import annotations

from typing import Optional

from ..paths import CORPUS
from .base import Proposer, UnavailableProposer


def make_proposer(opts: dict, corpus_id: Optional[str] = None) -> Proposer:
    """Build the proposer named in opts. A proposer that cannot be built (no API key, no corpus
    case for scripted) becomes one that fails at the LLM stage, so the contract check and setup
    still run and report."""
    try:
        if opts["proposer"] == "scripted":
            d = CORPUS / corpus_id if corpus_id else None
            if d is None or not d.exists():
                raise RuntimeError("the scripted proposer needs a corpus case (it replays known_bad then known_good)")
            from .scripted import ScriptedProposer

            return ScriptedProposer.for_corpus_case(d, opts.get("prover", "verus"))
        if opts["proposer"] == "openai":
            from .openai_proposer import OpenAIProposer

            return OpenAIProposer(opts)
        raise RuntimeError(f"unknown proposer `{opts['proposer']}`")
    except Exception as e:  # noqa: BLE001 - reported at the LLM stage
        return UnavailableProposer(opts["proposer"], opts.get("model") or "unavailable", e)
