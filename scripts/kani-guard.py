#!/usr/bin/env python3
"""Run one Kani (or any) command under a hard wall-clock and memory guard.

    scripts/kani-guard.py [--timeout S] [--rss-mb MB] [--min-free-pct P] [--log FILE] -- cmd args...

- The command starts in its own session / process group.
- Every second the guard sums the RSS of every process in that group *and* every descendant of
  the root (in case a tool moves a child into a new group), and records the peak.
- It kills the whole tree (SIGKILL to the group and to every descendant pid, repeated until
  none remain) when: the wall-clock timeout passes (default 600 s, max 900 s), the tree's
  total RSS exceeds --rss-mb (default 6144), or system free memory
  (sysctl kern.memorystatus_level, percent) drops below --min-free-pct (default 12).
- SIGINT / SIGTERM / SIGHUP to the guard also kill the tree before the guard exits.
- Prints one JSON line on stderr at the end: {"guard": {...}} with status, reason,
  elapsed seconds, peak RSS (MB) and leftover pids (should be []).
Exit code: the child's exit code, or 124 timeout, 125 rss cap, 126 low system memory.
"""
import argparse
import json
import os
import signal
import subprocess
import sys
import time

POLL = 1.0


def ps_table():
    """[(pid, ppid, pgid, rss_kb, comm)] for every process."""
    try:
        out = subprocess.run(
            ["ps", "-axo", "pid=,ppid=,pgid=,rss=,stat=,comm="], capture_output=True, text=True, timeout=10
        ).stdout
    except Exception:
        return []
    rows = []
    for line in out.splitlines():
        parts = line.split(None, 5)
        if len(parts) < 5 or parts[4].startswith("Z"):
            continue  # zombies hold no memory and cannot be killed
        try:
            rows.append((int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3]), parts[5] if len(parts) > 5 else ""))
        except ValueError:
            continue
    return rows


def tree(root, pgid):
    """Processes in the group or descended from root (root=None once the child is reaped:
    its pid may then be reused, so only the group, whose id stays reserved, is safe)."""
    rows = ps_table()
    kids = {}
    for r in rows:
        kids.setdefault(r[1], []).append(r)
    found = {r[0]: r for r in rows if r[2] == pgid}
    stack = ([root] if root is not None else []) + list(found.keys())
    seen = set()
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        for r in kids.get(p, []):
            found[r[0]] = r
            stack.append(r[0])
    return found


def free_pct():
    try:
        return int(subprocess.run(["sysctl", "-n", "kern.memorystatus_level"], capture_output=True, text=True, timeout=5).stdout.strip())
    except Exception:
        return 100


def kill_tree(root, pgid):
    for _ in range(20):
        procs = tree(root, pgid)
        procs.pop(os.getpid(), None)
        if not procs:
            return []
        try:
            os.killpg(pgid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        except PermissionError:
            pass
        for pid in procs:
            try:
                os.kill(pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
        time.sleep(0.5)
    left = tree(root, pgid)
    left.pop(os.getpid(), None)
    return sorted(left.keys())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=float, default=600)
    ap.add_argument("--rss-mb", type=float, default=6144)
    ap.add_argument("--min-free-pct", type=int, default=12)
    ap.add_argument("--log", default=None, help="write the child's stdout+stderr here instead of inheriting")
    ap.add_argument("cmd", nargs=argparse.REMAINDER)
    a = ap.parse_args()
    cmd = a.cmd[1:] if a.cmd and a.cmd[0] == "--" else a.cmd
    if not cmd:
        ap.error("no command")
    timeout = min(a.timeout, 900)

    out = open(a.log, "w") if a.log else None
    t0 = time.time()
    child = subprocess.Popen(cmd, stdout=out, stderr=subprocess.STDOUT if out else None, start_new_session=True)
    pgid = child.pid
    state = {"reason": None}

    def on_signal(sig, _frm):
        state["reason"] = f"guard got signal {sig}"
        kill_tree(child.pid, pgid)
        sys.exit(130)

    for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(s, on_signal)

    peak_mb = 0.0
    peak_procs = []
    code = None
    while True:
        try:
            code = child.wait(timeout=POLL)
            break
        except subprocess.TimeoutExpired:
            pass
        procs = tree(child.pid, pgid)
        rss_mb = sum(r[3] for r in procs.values()) / 1024.0
        if rss_mb > peak_mb:
            peak_mb = rss_mb
            peak_procs = sorted({r[4].rsplit("/", 1)[-1] for r in procs.values()})
        el = time.time() - t0
        if el > timeout:
            state["reason"] = f"timeout after {el:.0f}s"
            code = 124
        elif rss_mb > a.rss_mb:
            state["reason"] = f"rss {rss_mb:.0f} MB > cap {a.rss_mb:.0f} MB"
            code = 125
        else:
            fp = free_pct()
            if fp < a.min_free_pct:
                state["reason"] = f"system free memory {fp}% < {a.min_free_pct}%"
                code = 126
        if state["reason"]:
            sys.stderr.write(f"[kani-guard] killing process tree: {state['reason']}\n")
            break
    # Always sweep: the child may have exited but left grandchildren behind.
    kill_tree(child.pid if child.returncode is None else None, pgid)
    try:
        child.wait(timeout=5)
    except Exception:
        pass
    left = kill_tree(None, pgid)
    summary = {
        "guard": {
            "exit": code,
            "reason": state["reason"],
            "elapsedS": round(time.time() - t0, 1),
            "peakRssMb": round(peak_mb),
            "peakProcs": peak_procs,
            "leftover": left,
        }
    }
    sys.stderr.write(json.dumps(summary) + "\n")
    if out:
        out.write("\n" + json.dumps(summary) + "\n")
        out.close()
    sys.exit(code if code is not None else 1)


if __name__ == "__main__":
    main()
