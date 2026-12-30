import os

from vopt.vlab import claim_target


def test_claim_touches_sources_only_when_owner_changes(tmp_path):
    a, b, tgt = tmp_path / "a", tmp_path / "b", tmp_path / "target"
    for d in (a, b):
        (d / "src").mkdir(parents=True)
        (d / "src" / "lib.rs").write_text("")
        (d / "target").mkdir()
        (d / "target" / "x.rs").write_text("")
        os.utime(d / "src" / "lib.rs", (1, 1))
        os.utime(d / "target" / "x.rs", (1, 1))
    claim_target(a, tgt)
    assert (a / "src" / "lib.rs").stat().st_mtime > 1
    assert (a / "target" / "x.rs").stat().st_mtime == 1
    os.utime(a / "src" / "lib.rs", (1, 1))
    claim_target(a, tgt)  # same owner: untouched
    assert (a / "src" / "lib.rs").stat().st_mtime == 1
    claim_target(b, tgt)  # new owner: rebuilt
    assert (b / "src" / "lib.rs").stat().st_mtime > 1


def test_claim_touches_when_contents_change_in_place(tmp_path):
    a, tgt = tmp_path / "a", tmp_path / "target"
    (a / "src").mkdir(parents=True)
    f = a / "src" / "lib.rs"
    f.write_text("fn x() {}")
    claim_target(a, tgt)
    f.write_text("fn y() {}")  # same path, new contents, old mtime
    os.utime(f, (1, 1))
    claim_target(a, tgt)
    assert f.stat().st_mtime > 1
