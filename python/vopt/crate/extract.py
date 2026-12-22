"""Extract a function from a real crate into a standalone crate Verus can take, and check back.

  vopt extract SRC.rs FN --subst T=f32 --out DIR
      copies FN (generic, possibly nested) and the same-file functions it calls into DIR/src/lib.rs
      with the type parameters filled in (vlab extract), writes DIR/Cargo.toml and
      DIR/extract.json (where it came from, every rewrite, what is trusted), and builds it.
      Region mode then runs on DIR as on any crate.

  vopt extract-check DIR PATCHED_SRC.rs [--proved FILE]
      extracts FN again from the patched real source and compares it, token by token, with the
      proved code (default DIR/src/lib.rs, i.e. after applying the run's patch). Equal means the
      real patch, instantiated at the same types, is exactly the code that was proved.
"""
from __future__ import annotations

import hashlib
import json
import tempfile
from pathlib import Path
from typing import Optional

from ..vlab import run_process, vlab

META = "extract.json"


def _subst_args(subst: dict[str, str]) -> list[str]:
    out = []
    for k, v in subst.items():
        out += ["--subst", f"{k}={v}"]
    return out


def run_extract(src: Path, fn: str, subst: dict[str, str]) -> dict:
    return vlab(["extract", "--file", str(src), "--fn", fn, *_subst_args(subst)])


def extract_crate(src: Path, fn: str, subst: dict[str, str], out: Path, name: Optional[str] = None) -> dict:
    """Write a standalone crate for FN. Returns the vlab result plus `dir` and `build`."""
    src = src.resolve()
    r = run_extract(src, fn, subst)
    if not r.get("ok"):
        return r
    name = name or ("extract_" + fn.split("::")[-1])
    out.mkdir(parents=True, exist_ok=True)
    (out / "src").mkdir(exist_ok=True)
    (out / "Cargo.toml").write_text(
        f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2021"\n\n[dependencies]\n'
    )
    sub = ", ".join(f"{k} = {v}" for k, v in subst.items())
    header = (
        f"//! Extracted by `vopt extract` from {src.name}: `{fn}` with {sub}.\n"
        "//! Copied token for token except the rewrites listed in extract.json.\n"
        "#![allow(clippy::all, unused_variables, unused_mut, dead_code)]\n\n"
    )
    (out / "src" / "lib.rs").write_text(header + r["code"])
    meta = {
        "source": str(src),
        "sourceSha256": hashlib.sha256(src.read_bytes()).hexdigest(),
        "fn": fn,
        "subst": subst,
        "fns": r["fns"],
        "rewrites": r["rewrites"],
        "trusted": r["trusted"],
    }
    (out / META).write_text(json.dumps(meta, indent=1) + "\n")
    rc, so, se = run_process(["cargo", "build", "--quiet"], cwd=out, timeout_s=600, merge_stderr=True)
    r.update({"dir": str(out), "build": rc == 0, "buildLog": (so + se)[-2000:]})
    if rc != 0:
        r["ok"] = False
        r.setdefault("problems", []).append("the extracted crate does not build (see buildLog)")
    return r


def check_back(dir_: Path, patched: Path, proved: Optional[Path] = None) -> dict:
    """Is the patched real function, extracted the same way, exactly the proved code?"""
    meta = json.loads((dir_ / META).read_text())
    r = run_extract(patched.resolve(), meta["fn"], meta["subst"])
    if not r.get("ok"):
        return {"ok": False, "detail": "extraction of the patched source failed", "problems": r.get("problems")}
    proved = proved or (dir_ / "src" / "lib.rs")
    with tempfile.NamedTemporaryFile("w", suffix=".rs", delete=False) as t:
        t.write(r["code"])
    c = vlab(["same-code", "--a", t.name, "--b", str(proved)])
    Path(t.name).unlink(missing_ok=True)
    return {
        "ok": bool(c.get("ok")),
        "detail": "the patched source's instance is exactly the proved code" if c.get("ok") else f"differs from the proved code: {c.get('diff')}",
        "fn": meta["fn"],
        "subst": meta["subst"],
        "rewrites": r["rewrites"],
    }
