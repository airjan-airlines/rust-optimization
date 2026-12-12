"""Repository layout (the Python package lives in <root>/python/vopt)."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CORPUS = ROOT / "corpus"
RUNS = ROOT / "runs"
WORK = ROOT / "work" / "runs"
VLAB_DIR = ROOT / "rust" / "vlab"
VLAB_BIN = VLAB_DIR / "target" / "release" / "vlab"
PROMPTS = ROOT / "orchestrator" / "prompts"
