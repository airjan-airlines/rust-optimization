"""Frozen float bounds: parsing the bound agent's answer and checking the lifted original."""
from types import SimpleNamespace

import pytest

from vopt.crate import bounds

SPEC = {
    "contracts": [{"fn": "f", "requires": ["ok(a)"], "ensures": ["rabs(fval(r) - fval(a)) <= U() * w(a)"]}],
    "helpers": "pub open spec fn w(a: f64) -> real { rabs(fval(a)) }\npub open spec fn ok(a: f64) -> bool { fin(a) }",
    "rationale": "x",
}


def test_parse_spec_tolerates_fence_and_prose():
    import json

    s = bounds.parse_spec("Here it is:\n```json\n" + json.dumps(SPEC) + "\n```\nthanks")
    assert s["contracts"][0]["fn"] == "f"
    with pytest.raises(ValueError):
        bounds.parse_spec("no json here")
    with pytest.raises(ValueError):
        bounds.validate({"contracts": [{"fn": "f", "ensures": []}]})


def _crate(tmp_path, body: str):
    (tmp_path / "src").mkdir(parents=True, exist_ok=True)
    (tmp_path / "src" / "lib.rs").write_text("verus! {\n" + SPEC["helpers"] + "\n" + body + "\n}\n")
    return SimpleNamespace(repo=str(tmp_path), pkg_dir=".", file="src/lib.rs")


def _lifted(req, ens):
    return [{"fn": "f", "spec": {"requires": req, "ensures": ens}}]


def test_check_accepts_exact_and_extra_ensures(tmp_path):
    st = _crate(tmp_path, "fn f() {}")
    ok = bounds.check(st, SPEC, _lifted(["ok (a)"], ["fin (r)", "rabs (fval (r) - fval (a)) <= U () * w (a)"]))
    assert ok == []


@pytest.mark.parametrize("req,ens,body,msg", [
    (["ok(a)"], ["rabs(fval(r) - fval(a)) <= 2.0 * U() * w(a)"], "", "missing or changed"),
    (["ok(a)", "fval(a) < 1.0"], ["rabs(fval(r) - fval(a)) <= U() * w(a)"], "", "requires must be exactly"),
    ([], ["rabs(fval(r) - fval(a)) <= U() * w(a)"], "", "requires must be exactly"),
    (["ok(a)"], ["rabs(fval(r) - fval(a)) <= U() * w(a)"], "spec fn U() -> real { 1 }", "must not (re)define"),
    (["ok(a)"], ["rabs(fval(r) - fval(a)) <= U() * w(a)"], "use crate::m::big as w;", "must not (re)define"),
    (["ok(a)"], ["rabs(fval(r) - fval(a)) <= U() * w(a)"], "spec fn w(a: f64) -> real { 9 }", "must not (re)define"),
])
def test_check_rejects_loosening(tmp_path, req, ens, body, msg):
    st = _crate(tmp_path, body)
    problems = bounds.check(st, SPEC, _lifted(req, ens))
    assert any(msg in p for p in problems), problems


def test_check_rejects_edited_helper(tmp_path):
    st = _crate(tmp_path, "")
    (tmp_path / "src" / "lib.rs").write_text((tmp_path / "src" / "lib.rs").read_text().replace("{ fin(a) }", "{ true }"))
    problems = bounds.check(st, SPEC, _lifted(["ok(a)"], ["rabs(fval(r) - fval(a)) <= U() * w(a)"]))
    assert any("verbatim" in p for p in problems)


def test_entry_required(tmp_path):
    st = _crate(tmp_path, "")
    assert any("must be a lifted entry" in p for p in bounds.check(st, SPEC, []))


def test_bound_view_has_no_harness(tmp_path):
    (tmp_path / "src").mkdir()
    (tmp_path / "src" / "lib.rs").write_text("pub fn f() {}\n// ---- vopt harness (test-only)\nfn vopt_pre() {}\n")
    bounds._strip_harness(tmp_path)
    assert "vopt_pre" not in (tmp_path / "src" / "lib.rs").read_text()


def test_helpers_from_several_calls(tmp_path):
    spec = dict(SPEC, helpers=[SPEC["helpers"], "pub open spec fn v(a: f64) -> real { fval(a) }"])
    st = _crate(tmp_path, "")
    problems = bounds.check(st, spec, _lifted(["ok(a)"], ["rabs(fval(r) - fval(a)) <= U() * w(a)"]))
    assert any("verbatim" in p and "fn v" in p for p in problems)


def test_draft_task_encourages_float_reordering():
    from types import SimpleNamespace as S

    from vopt.crate.prompts import draft_task

    t = draft_task(S(pkg="p", pkg_dir=".", repo="/o", target="f", file="src/lib.rs"), "CHECK", "/c", "src/lib.rs")
    assert "do not hold back for bit-exactness" in t and "CHECK --phase draft" in t
