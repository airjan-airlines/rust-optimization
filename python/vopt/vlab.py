"""Run `vlab <subcommand>` as a subprocess.

vlab prints one JSON object on stdout and streams tool output on stderr, which is forwarded
line by line (stage_log events). Each call gets its own process group so a stop or a timeout
kills cargo, rustc, verus and z3 underneath it too.
"""
from __future__ import annotations

import json
import hashlib
import os
import signal
import subprocess
import threading
import time
from pathlib import Path
from typing import Callable, Optional

from .paths import VLAB_BIN, VLAB_DIR


class Aborted(Exception):
    """The run was stopped (user, signal) while a subprocess was running."""


def _newest_mtime(d: Path) -> float:
    return max((p.stat().st_mtime for p in d.rglob("*") if p.is_file()), default=0.0)


def ensure_vlab(log: Callable[[str], None] = lambda s: None) -> None:
    """Build the release vlab binary if it is missing or older than its sources."""
    stale = not VLAB_BIN.exists()
    if not stale:
        bin_m = VLAB_BIN.stat().st_mtime
        stale = _newest_mtime(VLAB_DIR / "src") > bin_m or (VLAB_DIR / "Cargo.toml").stat().st_mtime > bin_m
    if stale:
        log("[vlab] building release binary...")
        subprocess.run(["cargo", "build", "--release", "-q"], cwd=VLAB_DIR, check=True)


def run_process(
    argv: list[str],
    *,
    cwd: Optional[Path] = None,
    env: Optional[dict] = None,
    on_log: Optional[Callable[[str], None]] = None,
    stop: Optional[threading.Event] = None,
    timeout_s: Optional[float] = None,
    merge_stderr: bool = False,
) -> tuple[int, str, str]:
    """Run argv in its own process group. Returns (exit code, stdout, stderr).

    stderr lines go to on_log as they arrive. Raises Aborted on stop, TimeoutError on timeout.
    """
    if stop is not None and stop.is_set():
        raise Aborted()
    p = subprocess.Popen(
        argv,
        cwd=cwd,
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT if merge_stderr else subprocess.PIPE,
        start_new_session=True,
        text=True,
        errors="replace",
    )
    out_chunks: list[str] = []
    err_lines: list[str] = []

    def read_out() -> None:
        assert p.stdout is not None
        for line in p.stdout:
            out_chunks.append(line)
            if merge_stderr and on_log:
                on_log(line.rstrip("\n"))

    def read_err() -> None:
        assert p.stderr is not None
        for line in p.stderr:
            err_lines.append(line)
            if on_log:
                on_log(line.rstrip("\n"))

    threads = [threading.Thread(target=read_out, daemon=True)]
    if not merge_stderr:
        threads.append(threading.Thread(target=read_err, daemon=True))
    for t in threads:
        t.start()

    deadline = time.monotonic() + timeout_s if timeout_s else None
    killed: Optional[str] = None
    while True:
        try:
            p.wait(timeout=0.2)
            break
        except subprocess.TimeoutExpired:
            pass
        if stop is not None and stop.is_set():
            killed = "abort"
        elif deadline is not None and time.monotonic() > deadline:
            killed = "timeout"
        if killed:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            p.wait()
            break
    for t in threads:
        t.join(timeout=5)
    if killed == "abort":
        raise Aborted()
    if killed == "timeout":
        raise TimeoutError(f"{Path(argv[0]).name} exceeded {timeout_s:.0f} s")
    return p.returncode, "".join(out_chunks), "".join(err_lines)


def claim_target(src_dir, target_dir) -> None:
    """Several source trees share one cargo target dir. Copies keep their files'
    mtimes, so cargo can take another tree's build as fresh and run stale code.
    The same happens when a tree's contents are replaced in place (an old file
    copied back over a newer one). When the tree or its contents differ from the
    last build into `target_dir`, touch this tree's sources so cargo rebuilds."""
    src, tgt = Path(src_dir).resolve(), Path(target_dir)
    files = sorted(
        f for f in src.rglob("*")
        if f.suffix in (".rs", ".toml") and "target" not in f.relative_to(src).parts and f.is_file()
    )
    h = hashlib.sha256(str(src).encode())
    for f in files:
        h.update(b"\0" + str(f.relative_to(src)).encode() + b"\0" + f.read_bytes())
    stamp = h.hexdigest()
    owner = tgt / ".vopt-owner"
    try:
        if owner.read_text() == stamp:
            return
    except OSError:
        pass
    now = time.time()
    for f in files:
        os.utime(f, (now, now))
    tgt.mkdir(parents=True, exist_ok=True)
    owner.write_text(stamp)


def vlab(
    args: list[str],
    *,
    on_log: Optional[Callable[[str], None]] = None,
    stop: Optional[threading.Event] = None,
    timeout_s: Optional[float] = None,
    target_dir: Optional[Path] = None,
) -> dict:
    """Run a vlab subcommand and return its JSON result."""
    env = dict(os.environ)
    if target_dir is not None:
        env["CARGO_TARGET_DIR"] = str(target_dir)
        if "--dir" in args:
            claim_target(args[args.index("--dir") + 1], target_dir)
    try:
        code, out, _ = run_process([str(VLAB_BIN), *args], env=env, on_log=on_log, stop=stop, timeout_s=timeout_s)
    except TimeoutError as e:
        raise RuntimeError(f"vlab {args[0]} exceeded {timeout_s} s") from e
    lines = out.strip().split("\n")
    try:
        v = json.loads(lines[-1] if lines else "")
    except json.JSONDecodeError:
        raise RuntimeError(f"vlab {args[0]} printed no JSON (exit {code}): {out[:500]}")
    if code != 0 or (isinstance(v, dict) and v.get("internalError")):
        raise RuntimeError(f"vlab {args[0]}: {v.get('internalError') if isinstance(v, dict) else None or f'exit {code}'}")
    return v


def kani_versions() -> dict:
    import re

    try:
        s = subprocess.run(["cargo", "kani", "--version"], capture_output=True, text=True, timeout=30).stdout
        kani = (re.search(r"Kani Rust Verifier ([\d.]+)", s) or [None, "unknown"])[1]
        cbmc = (re.search(r"CBMC ([\d.]+)", s) or [None, "unknown"])[1]
        return {"kani": kani, "cbmc": cbmc}
    except Exception:
        return {"kani": "not installed", "cbmc": "unknown"}
