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


def _vlab_spec(tmp_path: Path, src: str, *extra: str) -> dict:
    import json
    import subprocess

    from vopt.paths import VLAB_BIN

    if not Path(VLAB_BIN).exists():
        import pytest

        pytest.skip("vlab is not built")
    f = tmp_path / "a.rs"
    f.write_text(src)
    out = subprocess.run([str(VLAB_BIN), "crate-spec", "--file", str(f), "--fn", "f", *extra], capture_output=True, text=True).stdout
    return json.loads(out.strip().splitlines()[-1])


def test_crate_spec_rejects_cfg_inside_verus(tmp_path: Path):
    # A candidate that keeps only this machine's cfg branch would pass Verus, tests and the
    # erasure check here and be wrong on other targets, so cfg in verus! is never allowed.
    src = 'verus! {\nfn f(x: u8) -> (r: u8) ensures r == x {\n    #[cfg(target_arch = "aarch64")]\n    { x }\n    #[cfg(not(target_arch = "aarch64"))]\n    { x }\n}\n}\n'
    r = _vlab_spec(tmp_path, src)
    assert not r["ok"] and any("cfg" in p for p in r["problems"])


def test_crate_spec_requires_only_when_allowed(tmp_path: Path):
    src = "verus! {\nfn f(x: u8) -> (r: u8) requires x < 10, ensures r == x + 1 { x + 1 }\n}\n"
    assert not _vlab_spec(tmp_path, src)["ok"]
    r = _vlab_spec(tmp_path, src, "--allow-requires")
    assert r["ok"] and r["conditional"]


def test_crate_spec_needs_every_output_pinned(tmp_path: Path):
    src = "verus! {\nfn f(x: u8) -> (r: u8) ensures r >= x { x }\n}\n"
    r = _vlab_spec(tmp_path, src)
    assert not r["ok"] and any("pins output" in p for p in r["problems"])


def test_restore_comments_puts_back_dropped_comment_above_kept_line():
    from vopt.crate.pipeline import restore_comments

    orig = "fn f() {\n    if x {\n        // why this matters\n        // (a story)\n        y = g(1);\n    }\n}\n"
    new = "fn f() {\n    if fast { return; }\n    if x {\n        y = g(1);\n    }\n}\n"
    out = restore_comments(orig, new)
    assert "        // why this matters\n        // (a story)\n        y = g(1);" in out
    assert restore_comments(orig, out) == out  # idempotent


def test_keep_original_formatting_hides_reprint_only_changes():
    from vopt.crate.pipeline import keep_original_formatting

    orig = "fn f() {\n    let a = 1;\n    let b = if c { d } else { e };\n}\n"
    new = "fn f() {\n    let a = 2;\n    let b = if c {\n        d\n    } else {\n        e\n    };\n}\n"
    out = keep_original_formatting(orig, new)
    assert "let a = 2;" in out and "    let b = if c { d } else { e };" in out


def test_fatal_agent_errors_stop_the_run():
    import pytest

    from vopt.crate.pipeline import FatalAPIError, _check_agent

    _check_agent({"exit_status": "Submitted", "error": None})
    _check_agent({"exit_status": "TimeExceeded", "error": "took too long"})
    with pytest.raises(FatalAPIError):
        _check_agent({"exit_status": "RateLimitError", "error": "Your API key has reached its configured spend limit."})


def test_region_first_diff_names_the_input():
    from vopt.crate.region import _first_diff

    a = "case 0 in=[1]\ncase 0 out=2\ncase 1 in=[3]\ncase 1 out=6\n"
    b = "case 0 in=[1]\ncase 0 out=2\ncase 1 in=[3]\ncase 1 out=7\n"
    d = _first_diff(a, b)
    assert "in=[3]" in d and "out=6" in d and "out=7" in d
    assert _first_diff(a, a) is None


def test_region_task_renders():
    from pathlib import Path

    from vopt.crate import prompts

    class S:
        pkg, pkg_dir, repo, target, file, allow_requires = "p", ".", "/r", "t", "f.rs", False

        def path(self, x=""):
            return Path("/r") / x

    t = prompts.region_task(S(), "CHECK", "/c", "f.rs", "an idea")
    assert "CHECK --phase lift" in t and "CHECK --phase opt" in t and "/c" in t and "an idea" in t
