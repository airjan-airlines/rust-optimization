"""The Python prompt builders must produce exactly what the TypeScript ones did.

Regenerate the fixture (after an intentional prompt change) with:
    cd orchestrator && npx tsx ../python/tests/fixtures/ts_prompts.ts > ../python/tests/fixtures/ts_prompts.json
and re-hash the two big system prompts (see git history of this file's fixture step).
"""
import hashlib
import json
from pathlib import Path

from vopt import prompts

FIX = Path(__file__).parent / "fixtures"
INP = json.loads((FIX / "prompt_input.json").read_text())
TS = json.loads((FIX / "ts_prompts.json").read_text())


def sha(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()


def test_system_prompts():
    assert prompts.system_prompt("default") == TS["system"]
    assert prompts.system_prompt("bold") == TS["system_bold"]
    assert sha(prompts.verus_system_prompt("default")) == TS["verus_system_sha256"]
    assert sha(prompts.lift_system_prompt()) == TS["lift_system_sha256"]


def test_user_prompts():
    assert prompts.user_prompt(INP) == TS["user"]
    assert prompts.verus_user_prompt(INP) == TS["verus_user"]
    assert prompts.verus_repair_prompt(INP, INP["repair"]) == TS["verus_repair"]
    assert prompts.lift_user_prompt(INP["lift"]) == TS["lift_user"]
