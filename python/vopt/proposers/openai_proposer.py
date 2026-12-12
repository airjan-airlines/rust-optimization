"""OpenAI proposer: Responses API, streamed reasoning summaries, strict JSON-schema output.

Reasoning models reject `temperature` when reasoning effort is above "none", so temperature is
only sent for effort "none"; variety comes from the attempt history.
"""
from __future__ import annotations

import json
import os
import re
import time
from typing import Optional

from .. import prompts
from ..apierr import is_fatal_api_error, is_transient_api_error
from ..events import PROPOSAL_KEYS
from .base import LiftContext, ProposeContext, Proposer

DEFAULT_MODEL = "gpt-6-astra"
DEFAULT_EFFORT = "high"
NET_BACKOFF_S = [10, 30, 60, 120, 180]  # waits between resends after a network failure


def _unfence(code: str) -> str:
    m = re.match(r"^\s*```(?:rust|rs)?\s*\n([\s\S]*?)\n```\s*$", code)
    return m.group(1) if m else code


def _parse_proposal(out: str) -> dict:
    try:
        p = json.loads(out)
    except json.JSONDecodeError:
        raise ValueError("output was not valid JSON")
    if not isinstance(p, dict):
        raise ValueError("output was not a JSON object")
    missing = [k for k in PROPOSAL_KEYS if k not in p]
    if missing:
        raise ValueError(f"output is missing {missing}")
    if not isinstance(p["code"], str) or not p["code"]:
        raise ValueError("`code` must be a non-empty string")
    if p["confidence"] not in ("low", "medium", "high"):
        raise ValueError("`confidence` must be low, medium or high")
    for k in ("changes", "edge_cases_considered"):
        if not isinstance(p[k], list) or not all(isinstance(x, str) for x in p[k]):
            raise ValueError(f"`{k}` must be a list of strings")
    return {k: p[k] for k in PROPOSAL_KEYS} | {"code": _unfence(p["code"])}


class OpenAIProposer(Proposer):
    name = "openai"
    can_repair = True
    can_lift = True

    def __init__(self, opts: dict):
        if not os.environ.get("OPENAI_API_KEY"):
            raise RuntimeError("OPENAI_API_KEY is not set (add it to .env in the repo root)")
        from openai import OpenAI

        self.client = OpenAI()
        self.opts = opts
        self.model = opts.get("model") or DEFAULT_MODEL
        self.effort = opts.get("reasoningEffort") or DEFAULT_EFFORT
        self.summaries = True
        self.usage: dict = {}

    # ---- public

    def propose(self, ctx: ProposeContext) -> dict:
        base = {
            "attempt": ctx.attempt,
            "maxAttempts": self.opts["maxAttempts"],
            "reference": ctx.reference,
            "entries": ctx.entries,
            "frozenTypes": ctx.frozen_types,
            "bestCode": ctx.best["code"],
            "bestBench": ctx.best["bench"],
            "bestAttempt": ctx.best["attempt"],
            "history": ctx.history,
            "minGainPct": self.opts["minGainPct"],
            "maxRegressPct": self.opts["maxRegressPct"],
        }
        if ctx.prover == "verus" and ctx.verus is not None:
            p = base | {"verus": ctx.verus}
            text = prompts.verus_repair_prompt(p, ctx.repair) if ctx.repair else prompts.verus_user_prompt(p)
            return self._with_retries(ctx, prompts.verus_system_prompt(self.opts.get("style")), text)
        return self._with_retries(ctx, prompts.system_prompt(self.opts.get("style")), prompts.user_prompt(base))

    def lift(self, ctx: LiftContext) -> dict:
        text = prompts.lift_user_prompt(
            {
                "reference": ctx.reference,
                "frozenTypes": ctx.frozen_types,
                "entries": ctx.entries,
                "round": ctx.round,
                "maxRounds": ctx.max_rounds,
                "previous": ctx.previous,
            }
        )
        return self._with_retries(ctx, prompts.lift_system_prompt(), text)

    def complete_json(self, ctx, instructions: str, text: str, schema: dict, name: str = "result") -> dict:
        """One structured call with the same retry rules (used by crate mode)."""
        return self._with_retries(ctx, instructions, text, schema=schema, schema_name=name)

    # ---- internals

    def _with_retries(self, ctx, instructions: str, text: str, schema: Optional[dict] = None, schema_name: str = "proposal") -> dict:
        last_err: Optional[Exception] = None
        bad_replies = 0
        net_failures = 0
        while True:
            try:
                return self._once(ctx, instructions, text, last_err if bad_replies > 0 else None, schema, schema_name)
            except Exception as e:  # noqa: BLE001
                if ctx.stop.is_set() or is_fatal_api_error(e):
                    raise
                last_err = e
                # Network drops, server errors, rate limits: wait and resend the same prompt.
                if is_transient_api_error(e):
                    net_failures += 1
                    if net_failures > len(NET_BACKOFF_S):
                        raise
                    wait = NET_BACKOFF_S[net_failures - 1]
                    ctx.on_thinking(f"\n[API connection problem ({str(e)[:120]}); retrying in {wait} s, try {net_failures} of {len(NET_BACKOFF_S)}]\n")
                    if ctx.stop.wait(wait):
                        raise
                    continue
                # Organizations without verification cannot stream reasoning summaries.
                if self.summaries and re.search(r"summar|verif", str(e), re.I):
                    self.summaries = False
                    ctx.on_thinking("\n[reasoning summaries unavailable for this API key; continuing without them]\n")
                    continue
                bad_replies += 1
                if bad_replies >= 2:
                    raise

    def _once(self, ctx, instructions: str, text: str, prev_err: Optional[Exception], schema: Optional[dict], schema_name: str) -> dict:
        note = (
            f"\n\nYour previous reply could not be used ({str(prev_err)[:300]}). Reply again with valid JSON matching the schema."
            if prev_err
            else ""
        )
        reasoning: dict = {"effort": self.effort}
        if self.summaries:
            reasoning["summary"] = "auto"
        req: dict = {
            "model": self.model,
            "instructions": instructions,
            "input": text + note,
            "reasoning": reasoning,
            "text": {"format": {"type": "json_schema", "name": schema_name, "strict": True, "schema": schema or prompts.PROPOSAL_SCHEMA}},
            "max_output_tokens": 64_000,
            "stream": True,
        }
        if self.effort == "none" and self.opts.get("temperature") is not None:
            req["temperature"] = self.opts["temperature"]
        stream = self.client.responses.create(**req)
        out = ""
        parts = 0
        status = ""
        try:
            for ev in stream:
                if ctx.stop.is_set():
                    raise RuntimeError("aborted")
                t = ev.type
                if t == "response.reasoning_summary_part.added":
                    if parts > 0:
                        ctx.on_thinking("\n\n")
                    parts += 1
                elif t == "response.reasoning_summary_text.delta":
                    ctx.on_thinking(ev.delta or "")
                elif t == "response.output_text.delta":
                    out += ev.delta or ""
                elif t in ("response.completed", "response.incomplete"):
                    resp = ev.response
                    status = getattr(resp, "status", t) or t
                    usage = resp.usage.model_dump() if getattr(resp, "usage", None) else {}
                    for k, v in usage.items():
                        if isinstance(v, (int, float)) and not isinstance(v, bool):
                            self.usage[k] = self.usage.get(k, 0) + v
                    if t == "response.incomplete":
                        details = resp.incomplete_details.model_dump() if getattr(resp, "incomplete_details", None) else {}
                        raise RuntimeError(f"response incomplete: {json.dumps(details)}")
                elif t == "response.failed":
                    err = getattr(ev.response, "error", None)
                    raise RuntimeError(f"response failed: {getattr(err, 'message', 'unknown')}")
                elif t == "error":
                    raise RuntimeError(getattr(ev, "message", None) or "stream error")
        finally:
            close = getattr(stream, "close", None)
            if close:
                close()
        if not out:
            raise RuntimeError(f"empty output (status {status or 'unknown'})")
        if schema is not None:
            try:
                return json.loads(out)
            except json.JSONDecodeError:
                raise ValueError("output was not valid JSON")
        return _parse_proposal(out)
