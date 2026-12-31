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
    deny_read: Optional[list] = None,
) -> dict:
    """Run the agent on `task` in `cwd`. Returns {exit_status, submission, steps, seconds}.
    `deny_read`: path globs the agent must not read (enforced only on the Claude Code backend).
    A model named `cc/<model>` runs as a sandboxed Claude Code instance instead (see run_claude_code)."""
    if model.startswith("cc/"):
        # a dropped connection loses the session; start it again (fresh) a couple of times
        # before giving up. Usage limits and login problems are not retried.
        for attempt in range(3):
            traj = trajectory if attempt == 0 or trajectory is None else trajectory.with_name(trajectory.stem + f"-net{attempt}" + trajectory.suffix)
            r = run_claude_code(task, cwd, model=model[3:], effort=effort, step_limit=step_limit, wall_s=wall_s,
                                cmd_timeout_s=cmd_timeout_s, env=env, on_step=on_step, stop=stop, trajectory=traj,
                                deny_read=deny_read)
            if not is_transient(r) or (stop is not None and stop.is_set()) or attempt == 2:
                return r
            on_step({"kind": "observation", "step": r.get("steps", 0), "output": f"API connection failed ({(r.get('error') or '')[:200]}); retrying in {120 * (attempt + 1)} s"})
            time.sleep(120 * (attempt + 1))
        return r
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


# ---------------------------------------------------------------------------- Claude Code backend

CC_SYSTEM = SYSTEM.replace(
    "You act by calling the `bash` tool, one command per call. Every command runs in a new\nshell in the crate's directory; use absolute paths or `cd dir && ...`.",
    "You act with the Bash, Read, Edit, Write, Grep and Glob tools. Bash commands start in the\ncrate's directory; use absolute paths or `cd dir && ...`. You are sandboxed: there is no\nnetwork, and you can only write inside the run directory and the cargo target directory.",
).replace("When the task is done, submit by CALLING THE bash TOOL", "When the task is done, submit by CALLING THE Bash TOOL")

SECRET_ENV = re.compile(r"(API_KEY|TOKEN|SECRET|PASSWORD|CREDENTIAL)|^(OPENAI|GROQ|ANTHROPIC|AWS|GH_|GITHUB)", re.I)


def _cc_env(env: Optional[dict], cmd_timeout_s: int) -> dict:
    """The child's environment: ours (or the caller's) minus every secret."""
    base = dict(env) if env else dict(os.environ)
    out = {k: v for k, v in base.items() if not SECRET_ENV.search(k)}
    ms = str(cmd_timeout_s * 1000)
    out.update({"BASH_DEFAULT_TIMEOUT_MS": ms, "BASH_MAX_TIMEOUT_MS": ms, "CARGO_NET_OFFLINE": "true",
                "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1", "DISABLE_AUTOUPDATER": "1"})
    return out


def cc_write_dirs(cwd: Path) -> list[Path]:
    """Where the agent may write: its run directory (cwd's parent: the scratch copy, candidate,
    harness and check outputs live there) and the shared cargo target dirs."""
    from .ws import WORK
    return [cwd.resolve().parent, (WORK / ".crate-target").resolve()]


def cc_settings(write_dirs: list[Path], cmd_timeout_s: int, deny_read: Optional[list] = None) -> dict:
    root = Path(__file__).resolve().parents[3]
    edits = [f"Edit(/{d}/**)" for d in write_dirs]  # `//abs/path` = absolute path in a rule
    secrets = [f"Read(/{root}/.env)", "Read(~/.ssh/**)", "Read(~/.aws/**)", "Read(~/.config/gh/**)", "Read(~/.netrc)"]
    secrets += [f"Read(/{g})" for g in deny_read or []]  # the sandbox applies Read denies to Bash too
    return {
        "sandbox": {
            "enabled": True, "autoAllowBashIfSandboxed": True, "allowUnsandboxedCommands": False,
            "network": {"allowedDomains": []},
        },
        "permissions": {
            "defaultMode": "dontAsk",
            "allow": ["Read", "Grep", "Glob", "Bash", *edits],
            "deny": ["WebFetch", "WebSearch", *secrets],
            "additionalDirectories": [str(d) for d in write_dirs],
        },
        "env": {"BASH_DEFAULT_TIMEOUT_MS": str(cmd_timeout_s * 1000), "BASH_MAX_TIMEOUT_MS": str(cmd_timeout_s * 1000)},
    }


CC_TRANSIENT = re.compile(r"can.t reach the API|api_error|API Error|overloaded|ECONNRESET|ETIMEDOUT|ENOTFOUND|socket hang up|network|fetch failed|timed? ?out|\b5\d\d\b", re.I)


def is_transient(r: dict) -> bool:
    """A Claude Code run that died on a network/API hiccup (worth retrying), not on a usage limit."""
    if r.get("submission") or r.get("exit_status") not in ("ClaudeCodeError", "NoSubmission"):
        return False
    err = r.get("error") or ""
    return not CC_FATAL.search(err) and bool(CC_TRANSIENT.search(err))


CC_FATAL = re.compile(r"usage limit|limit reached|usage_limit|hit your [\w-]+ limit|out of usage|rate.?limit|not logged in|please run /login|invalid api key|credit balance", re.I)


def run_claude_code(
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
    deny_read: Optional[list] = None,
) -> dict:
    """Run headless Claude Code (`claude -p`, the user's Claude login, no API credits) on `task`
    in `cwd`, isolated like the API agent but tighter: OS sandbox for Bash (no network, writes
    only in cc_write_dirs), Edit/Write only there, no user settings/MCP/plugins/CLAUDE.md/web
    tools, no saved session, secrets removed from the environment. Steps (tool calls) and wall
    time are enforced here. Same submission convention as the API agent."""
    import json
    import subprocess
    import tempfile

    write_dirs = cc_write_dirs(cwd)
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="vopt-cc-") as td:
        sp, mp = Path(td) / "settings.json", Path(td) / "mcp.json"
        sp.write_text(json.dumps(cc_settings(write_dirs, cmd_timeout_s, deny_read)))
        mp.write_text('{"mcpServers": {}}')
        cmd = ["claude", "-p", "--output-format", "stream-json", "--verbose", "--no-session-persistence",
               "--setting-sources", "", "--settings", str(sp), "--strict-mcp-config", "--mcp-config", str(mp),
               "--tools", "Bash,Read,Edit,Write,Grep,Glob", "--permission-mode", "dontAsk",
               "--system-prompt", CC_SYSTEM, "--model", model, "--effort", effort,
               *sum((["--add-dir", str(d)] for d in write_dirs), [])]
        p = subprocess.Popen(cmd, cwd=str(cwd), env=_cc_env(env, cmd_timeout_s), stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1)
        p.stdin.write(task)
        p.stdin.close()
        killer_reason: list[str] = []

        def watchdog():
            while p.poll() is None:
                if stop is not None and stop.is_set():
                    killer_reason.append("Stopped")
                elif time.time() - t0 > wall_s:
                    killer_reason.append("LimitsExceeded: wall time")
                if killer_reason:
                    p.terminate()
                    return
                time.sleep(1)

        threading.Thread(target=watchdog, daemon=True).start()
        steps, submission, final, err = 0, None, None, None
        traj = open(trajectory, "w") if trajectory else None
        try:
            for line in p.stdout:
                if traj:
                    traj.write(line)
                try:
                    d = json.loads(line)
                except ValueError:
                    continue
                if d.get("type") == "assistant":
                    content = d.get("message", {}).get("content") or []
                    thought = "\n".join(c.get("text", "") or c.get("thinking", "") for c in content if c.get("type") in ("text", "thinking"))[:4000]
                    for c in content:
                        if c.get("type") != "tool_use":
                            continue
                        steps += 1
                        inp = c.get("input") or {}
                        shown = inp.get("command") or json.dumps(inp)
                        on_step({"kind": "action", "step": steps, "thought": thought, "command": f"[{c.get('name')}] {shown}"[:6000]})
                        m = SUBMIT_RE.search(inp.get("command") or "")
                        if m:
                            submission = m.group(1) + "\n"
                    if submission is not None:
                        p.terminate()
                        break
                    if steps >= step_limit:
                        killer_reason.append("LimitsExceeded: step limit")
                        p.terminate()
                        break
                elif d.get("type") == "user":
                    for c in d.get("message", {}).get("content") or []:
                        if isinstance(c, dict) and c.get("type") == "tool_result":
                            out = c.get("content")
                            if isinstance(out, list):
                                out = "\n".join(x.get("text", "") for x in out if isinstance(x, dict))
                            on_step({"kind": "observation", "step": steps, "output": str(out)[-3000:]})
                elif d.get("type") == "result":
                    final = d
        finally:
            if traj:
                traj.close()
            try:
                p.wait(timeout=30)
            except subprocess.TimeoutExpired:
                p.kill()
        stderr = (p.stderr.read() or "")[-2000:]
    if submission is not None:
        status = "Submitted"
    elif killer_reason:
        status = killer_reason[0].split(":")[0]
        err = killer_reason[0]
    else:
        status = "NoSubmission"
        text = str((final or {}).get("result") or "") + "\n" + stderr
        err = text[-2000:]
        if final is None or final.get("is_error") or CC_FATAL.search(text):
            status = "ClaudeCodeError"
    return {"exit_status": status, "submission": (submission or "").strip(), "error": err, "steps": steps,
            "seconds": round(time.time() - t0, 1)}
