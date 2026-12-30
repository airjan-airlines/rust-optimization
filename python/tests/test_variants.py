from types import SimpleNamespace

from vopt.crate import bounds


def _st(tmp_path):
    (tmp_path / "src").mkdir()
    (tmp_path / "src" / "lib.rs").write_text("")
    return SimpleNamespace(pkg_dir=".", file="src/lib.rs", repo=str(tmp_path))


def test_either_variant_is_accepted(tmp_path):
    spec = bounds.validate({"contracts": [
        {"fn": "f", "variant": "exact", "requires": [], "ensures": ["same(r, fadd(a, b))"]},
        {"fn": "f", "variant": "bound", "requires": ["fin(a)"], "ensures": ["rabs(fval(r) - (fval(a) + fval(b))) <= B"]},
    ]})
    st = _st(tmp_path)
    exact = [{"fn": "f", "spec": {"requires": [], "ensures": ["same(r, fadd(a,b))"]}}]
    bound = [{"fn": "f", "spec": {"requires": ["fin(a)"], "ensures": ["rabs(fval(r) - (fval(a) + fval(b))) <= B"]}}]
    neither = [{"fn": "f", "spec": {"requires": [], "ensures": ["r == 0"]}}]
    assert bounds.check(st, spec, exact) == []
    assert bounds.check(st, spec, bound) == []
    p = bounds.check(st, spec, neither)
    assert p and "exactly ONE" in p[0]


def test_duplicate_variant_rejected():
    import pytest
    with pytest.raises(ValueError):
        bounds.validate({"contracts": [{"fn": "f", "variant": "exact", "ensures": ["x"]}, {"fn": "f", "variant": "exact", "ensures": ["y"]}]})
