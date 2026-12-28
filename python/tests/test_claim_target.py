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
