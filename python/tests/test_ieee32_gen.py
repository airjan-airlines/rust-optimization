"""ieee32.rs is generated from ieee64.rs; it must never be edited by hand or drift."""
import importlib.util
from pathlib import Path

CRATE = Path(__file__).resolve().parents[1] / "vopt" / "crate"


def test_ieee32_up_to_date():
    spec = importlib.util.spec_from_file_location("gen_ieee32", CRATE / "gen_ieee32.py")
    g = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(g)
    assert (CRATE / "ieee32.rs").read_text() == g.generate(), "run python3 vopt/crate/gen_ieee32.py"


def test_ieee32_has_no_f64_constants():
    s = (CRATE / "ieee32.rs").read_text()
    code = "\n".join(l.split("//")[0] for l in s.splitlines())
    for c in ["1074", "1075", "9007199254740992", "0x7ff", "52u64", "971"]:
        assert c not in code, c
