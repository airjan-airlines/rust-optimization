"""Run logs: every event is appended to runs/<runId>.jsonl (the web UI replays these files)."""
from __future__ import annotations

import json
import random
import re
import string
import time
from pathlib import Path
from typing import Callable, Optional

from .paths import RUNS


class RunLog:
    def __init__(self, run_id: str, file: Optional[Path]):
        self.id = run_id
        self.file = file
        self.events: list[dict] = []
        self.done = False
        self._subs: list[Callable[[dict], None]] = []

    def push(self, e: dict) -> None:
        self.events.append(e)
        if self.file is not None:
            with self.file.open("a") as f:
                f.write(json.dumps(e, separators=(",", ":")) + "\n")
        if e.get("t") == "run_finished":
            self.done = True
        for s in self._subs:
            s(e)

    def subscribe(self, fn: Callable[[dict], None]) -> None:
        self._subs.append(fn)


def create_log(run_id: str, persist: bool = True) -> RunLog:
    RUNS.mkdir(parents=True, exist_ok=True)
    return RunLog(run_id, RUNS / f"{run_id}.jsonl" if persist else None)


def new_run_id(tag: str = "run") -> str:
    stamp = time.strftime("%Y%m%d-%H%M%S")
    rnd = "".join(random.choice(string.ascii_lowercase + string.digits) for _ in range(4))
    clean = re.sub(r"[^\w-]", "", tag)
    return f"{stamp}-{clean}-{rnd}"
