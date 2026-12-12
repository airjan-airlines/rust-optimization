"""Crate-mode helpers that do not need cargo or Verus."""
from pathlib import Path

from vopt.crate import ws
from vopt.crate.pipeline import _fn_path, format_check
from vopt.crate.prompts import parse_json_array


def test_fn_path_maps_erasure_keys():
    assert _fn_path("core::fn vopt_envelope_calc_exp") == "core::vopt_envelope_calc_exp"
    assert _fn_path("core::impl Chip fn vopt_mix") == "Chip::vopt_mix"
    assert _fn_path("fn vopt_helper") == "vopt_helper"
    assert _fn_path("core::struct Foo") is None


def test_import_vstd_goes_after_inner_attrs_and_comments(tmp_path: Path):
    lib = tmp_path / "lib.rs"
    lib.write_text("// header\n#![warn(missing_docs)]\n#![doc = include_str!(\"x.md\")]\n\n/*\n* license\n*/\nmod core;\n")
    ws.import_vstd(lib)
    ws.import_vstd(lib)  # idempotent
    s = lib.read_text()
    assert s.count("use vstd::prelude::*;") == 1
    assert s.index("use vstd::prelude::*;") > s.index("*/")
    assert s.index("use vstd::prelude::*;") < s.index("mod core;")


def test_add_vstd_into_existing_dependencies(tmp_path: Path):
    m = tmp_path / "Cargo.toml"
    m.write_text('[package]\nname = "x"\n\n[dependencies]\nfoo = "1"\n')
    root = tmp_path / "root.toml"
    root.write_text("[workspace]\n")
    ws.add_vstd(m, root, "/p/vstd")
    s = m.read_text()
    assert s.count("[dependencies]") == 1
    assert f'vstd = "{ws.VSTD_VERSION}"' in s
    assert "[package.metadata.verus]\nverify = true" in s
    assert 'vstd = { path = "/p/vstd" }' in root.read_text()


def test_candidate_region_round_trip(tmp_path: Path):
    repo = tmp_path / "repo"
    (repo / "src").mkdir(parents=True)
    f = repo / "src/lib.rs"
    f.write_text("verus! {\n    fn f() {}\n    // vopt:candidate:begin\n    fn vopt_f() {}\n    // vopt:candidate:end\n}\n")
    st = ws.State(repo_src="", repo=str(repo), pkg="x", pkg_dir=".", manifest="", plain_target="", verus_target="", baseline="", run_dir=str(tmp_path), file="src/lib.rs", target="f")
    assert ws.candidate_region(st).strip() == "fn vopt_f() {}"
    ws.set_candidate(st, "fn vopt_f() {\n    1;\n}")
    assert "    fn vopt_f() {\n        1;\n    }\n    // vopt:candidate:end" in f.read_text()
    assert st.cand_name == "vopt_f"
    st.target = "Chip::mix"
    assert st.cand_name == "Chip::vopt_mix"


def test_format_check_and_json_array():
    out = format_check([{"stage": "spec", "ok": True, "ms": 1}, {"stage": "erasure", "ok": False, "ms": 2, "detail": "x changed"}])
    assert "erasure  FAIL" in out and "x changed" in out
    assert parse_json_array('noise [{"file": "a.rs", "fn": "f"}] tail') == [{"file": "a.rs", "fn": "f"}]
    assert parse_json_array("nothing") == []
