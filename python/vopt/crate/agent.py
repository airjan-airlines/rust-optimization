"""A coding agent (mini-swe-agent) that works inside a crate's scratch copy.

The agent only edits files and runs commands in the scratch copy; the orchestrator re-runs
every check itself afterwards, so nothing the agent reports is trusted.
"""
from __future__ import annotations

import os
import re
import threading
import time
from pathlib import Path
from typing import Callable, Optional

SYSTEM = """You are an expert Rust and Verus engineer working inside a scratch copy of a real
crate. You act by calling the `bash` tool, one command per call. Every command runs in a new
shell in the crate's directory; use absolute paths or `cd dir && ...`.

Read code with rg, sed -n, cat. Edit files with small, exact edits (a heredoc'd python3
script that replaces an exact string and asserts it was found, or `sed -i ''` on macOS).
Never edit files outside the scratch copy. Never run `cargo clean` or delete target dirs.
Keep command output short (pipe through head/tail).

When the task is done, submit by CALLING THE bash TOOL with one command of exactly this shape, and nothing else in it:
echo COMPLETE_TASK_AND_SUBMIT_FINAL_OUTPUT && cat <<'VOPT_END'
<final answer>
VOPT_END
"""

INSTANCE = """{{task}}

<system_information>{{system}} {{release}} {{machine}}</system_information>
"""

OBSERVATION = (
    "{% if output.exception_info %}<exception>{{output.exception_info}}</exception>\n{% endif %}"
    "<returncode>{{output.returncode}}</returncode>\n"
    "{% if output.output | length < 12000 %}<output>\n{{output.output}}</output>"
    "{% else %}<output_head>\n{{output.output[:5000]}}</output_head>\n"
    "<elided>{{output.output | length - 10000}} characters</elided>\n"
    "<output_tail>\n{{output.output[-5000:]}}</output_tail>{% endif %}"
)


def _summ(msg: dict) -> str:
    """Text of one model message (Responses API object): reasoning summary + any text."""
    parts = []
    for item in msg.get("output", []) or []:
        t = item.get("type")
        if t == "reasoning":
            for s in item.get("summary") or []:
                parts.append(s.get("text", ""))
        elif t == "message":
            for c in item.get("content") or []:
                if c.get("text"):
                    parts.append(c["text"])
    return "\n".join(p for p in parts if p).strip()


def _obs_text(o: dict) -> str:
    out = o.get("output")
    if isinstance(out, str):
        return out
    c = o.get("content")
    if isinstance(c, str):
        return c
    if isinstance(c, list):
        return "\n".join(x.get("text", "") for x in c if isinstance(x, dict))
    return str(o)[:3000]


SUBMIT_RE = re.compile(r"echo COMPLETE_TASK_AND_SUBMIT_FINAL_OUTPUT\s*&&\s*cat <<'?VOPT_END'?\n(.*?)\n?VOPT_END", re.S)


def _text_submission(output: list) -> Optional[str]:
    for item in output:
        d = item if isinstance(item, dict) else (item.model_dump() if hasattr(item, "model_dump") else {})
        if d.get("type") != "message":
            continue
        for c in d.get("content") or []:
            m = SUBMIT_RE.search((c or {}).get("text") or "")
            if m:
                return m.group(1) + "\n"
    return None


GROQ_BASE = "https://api.groq.com/openai/v1"


def resolve_model(model: str) -> tuple[str, dict]:
    """`groq/<id>` runs on Groq's OpenAI-compatible Responses API (key: GROQ_API_KEY);
    anything else on OpenAI (`gpt-...` or `openai/gpt-...`). Groq has no reasoning summaries."""
    if model.startswith("groq/"):
        key = os.environ.get("GROQ_API_KEY")
        if not key:
            raise RuntimeError("GROQ_API_KEY is not set (put it in .env)")
        # Groq caps replies at 3072 tokens unless asked; reasoning alone can use that up
        return f"openai/{model[len('groq/'):]}", {"api_base": GROQ_BASE, "api_key": key, "max_output_tokens": 32768}
    return (model if model.startswith("openai/") else f"openai/{model}"), {}


def run_agent(
    task: str,
    cwd: Path,
    *,
    model: str,
    effort: str = "high",
    step_limit: int = 60,
    wall_s: int = 3600,
    cmd_timeout_s: int = 900,
    env: Optional[dict] = None,
    on_step: Callable[[dict], None] = lambda e: None,
    stop: Optional[threading.Event] = None,
    trajectory: Optional[Path] = None,
) -> dict:
    """Run the agent on `task` in `cwd`. Returns {exit_status, submission, steps, seconds}."""
    os.environ.setdefault("MSWEA_SILENT_STARTUP", "1")
    os.environ.setdefault("MSWEA_COST_TRACKING", "ignore_errors")
    from minisweagent.agents.default import DefaultAgent
    from minisweagent.environments.local import LocalEnvironment
    from minisweagent.exceptions import FormatError, LimitsExceeded, Submitted
    from minisweagent.models.litellm_response_model import LitellmResponseModel

    class CleanModel(LitellmResponseModel):
        """litellm's model_dump of response items adds keys the API rejects on replay."""

        def _prepare_messages_for_api(self, messages):
            def clean(x):
                if isinstance(x, dict):
                    return {k: clean(v) for k, v in x.items() if v is not None and not k.endswith("_")}
                if isinstance(x, list):
                    return [clean(v) for v in x]
                return x

            return [clean(i) for i in super()._prepare_messages_for_api(messages)]

        def _parse_actions(self, response):
            # some models (gpt-oss on Groq) write the submit command as plain text instead of a
            # bash call; accept it rather than looping on format errors
            try:
                return super()._parse_actions(response)
            except FormatError:
                sub = _text_submission(getattr(response, "output", []) or [])
                if sub is None:
                    raise
                raise Submitted({"role": "exit", "content": sub, "extra": {"exit_status": "Submitted", "submission": sub}})

    name, extra = resolve_model(model)
    m = CleanModel(
        model_name=name,
        model_kwargs={"reasoning": {"effort": effort, **({} if extra else {"summary": "auto"})}, **extra},
        cost_tracking="ignore_errors",
        observation_template=OBSERVATION,
    )
    e = LocalEnvironment(cwd=str(cwd), env=env or {}, timeout=cmd_timeout_s)

    class Streaming(DefaultAgent):
        def query(self):
            if stop is not None and stop.is_set():
                raise LimitsExceeded({"role": "exit", "content": "stopped", "extra": {"exit_status": "Stopped", "submission": ""}})
            msg = super().query()
            thought = _summ(msg)[:4000]
            for a in msg.get("extra", {}).get("actions", []):
                on_step({"kind": "action", "step": self.n_calls, "thought": thought, "command": a.get("command", "")[:6000]})
            return msg

        def execute_actions(self, message):
            out = super().execute_actions(message)
            for o in out:
                on_step({"kind": "observation", "step": self.n_calls, "output": _obs_text(o)[-3000:]})
            return out

    agent = Streaming(
        m,
        e,
        system_template=SYSTEM,
        instance_template=INSTANCE,
        step_limit=step_limit,
        cost_limit=0,
        wall_time_limit_seconds=wall_s,
        output_path=trajectory,
    )
    t0 = time.time()
    try:
        res = agent.run(task)
    except Exception as ex:  # noqa: BLE001
        res = {"exit_status": type(ex).__name__, "submission": "", "error": str(ex)[:2000]}
    return {
        "exit_status": res.get("exit_status"),
        "submission": (res.get("submission") or "").strip(),
        "error": res.get("error") or res.get("exception_str"),
        "steps": agent.n_calls,
        "seconds": round(time.time() - t0, 1),
    }
