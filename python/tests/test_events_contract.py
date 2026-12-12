"""Every saved run (TypeScript- or Python-produced) must match the UI event contract."""
import json
from pathlib import Path

import pytest

from vopt.events import check_event
from vopt.paths import RUNS

FILES = sorted(RUNS.glob("*.jsonl"))


@pytest.mark.skipif(not FILES, reason="no saved runs")
@pytest.mark.parametrize("f", FILES, ids=lambda p: p.name)
def test_saved_run_matches_contract(f: Path):
    probs = []
    for i, line in enumerate(f.read_text().splitlines(), 1):
        if line.strip():
            probs += [f"{i}: {p}" for p in check_event(json.loads(line))]
    assert not probs, probs[:10]
