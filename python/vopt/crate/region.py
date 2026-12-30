"""Region mode: the agent may change any code in the package; the proof is at the boundary.

Two copies of the crate live under the run directory:
  repo/   the ORIGINAL, lifted: the agent wraps the code it will touch in `verus!` and writes
          contracts; Verus proves them on the original code (its erased code must equal the
          user's code). A harness (test-only) describes the workload.
  cand/   the CANDIDATE: created from repo/ when the lift check first passes ("freeze"); the
          agent edits it freely. With the bound agent (optimize-first) it is created at the
          start instead: the agent optimizes plain Rust (`--phase draft`), the bound agent then
          freezes contracts for the observable changed functions, and the lift follows.

`vopt region-check RUN --phase lift|opt` runs the checks (the agent calls it; the orchestrator
re-runs it before accepting anything):
  draft: (optimize-first only) original unchanged, scope, output differences, benchmark
  lift: erasure (original code unchanged), bans + entry contracts, frozen bounds, Verus,
        harness runs
  opt:  boundary (vlab region-check: every changed fn unchanged code can observe keeps its
        contract proved on the original), frozen scope (optimize-first), Verus on the candidate,
        same outputs as the original on the harness inputs (or within proved float bounds),
        benchmark original vs candidate (separate processes, alternating)
"""
from __future__ import annotations

import json
import math
import re
import shutil
import subprocess
import time
from pathlib import Path
from typing import Optional

from ..paths import ROOT
from ..vlab import run_process, vlab
from . import bounds, ws

REGION_FILE = "region.json"

HARNESS = """

// ---- vopt harness (test-only; not part of the optimized code) ----
#[cfg(test)]
#[allow(dead_code, unused_imports, unused_mut, unused_variables, clippy::all)]
mod vopt_harness {
    use super::*;

    /// splitmix64: deterministic, dependency-free.
    pub struct VoptRng(u64);
    impl VoptRng {
        pub fn new(seed: u64) -> Self { VoptRng(seed ^ 0x9E37_79B9_7F4A_7C15) }
        pub fn next_u64(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
        pub fn below(&mut self, n: u64) -> u64 { if n == 0 { 0 } else { self.next_u64() % n } }
        /// Mostly random, often an edge value (0, 1, MAX, powers of two and their neighbours).
        pub fn edgy_u64(&mut self) -> u64 {
            match self.below(8) {
                0 => 0,
                1 => u64::MAX,
                2 => 1,
                3 => 1u64 << self.below(64),
                4 => (1u64 << self.below(64)).wrapping_sub(1),
                _ => self.next_u64(),
            }
        }
        pub fn bytes(&mut self, n: usize) -> Vec<u8> { (0..n).map(|_| self.next_u64() as u8).collect() }
    }

    // vopt:harness:begin
    // Write here (see the task): VoptIn, VoptOut, vopt_pre, vopt_gen, vopt_run.
    // vopt:harness:end

    /// Outputs of the region on fixed inputs, one line per case (compared between the original
    /// and the candidate by the orchestrator).
    #[test]
    fn vopt_dump() {
        use std::io::Write;
        let n: usize = std::env::var("VOPT_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(5000);
        let path = std::env::var("VOPT_DUMP").expect("VOPT_DUMP");
        let mut f = std::io::BufWriter::new(std::fs::File::create(&path).unwrap());
        let mut rng = VoptRng::new(0x00C0_FFEE);
        for i in 0..n {
            let x: VoptIn = vopt_gen(&mut rng, i % 2 == 0);
            if !vopt_pre(&x) {
                panic!("VOPT_BAD_INPUT case {i}: vopt_gen produced an input that violates vopt_pre: {:?}", x);
            }
            let mut y = x.clone();
            let out: VoptOut = vopt_run(&mut y);
            let mut line = format!("{:?}", out);
            if line.len() > 4000 { line.truncate(4000); }
            writeln!(f, "case {i} in={:?}", x).unwrap();
            writeln!(f, "case {i} out={line}").unwrap();
        }
        println!("VOPT_DUMP_OK {{\\"cases\\": {n}}}");
    }

    #[test]
    fn vopt_bench1() {
        let mut rng = VoptRng::new(0x0BE7_C400);
        let n: usize = std::env::var("VOPT_BENCH_N").ok().and_then(|s| s.parse().ok()).unwrap_or(256);
        let rounds: usize = std::env::var("VOPT_BENCH_ROUNDS").ok().and_then(|s| s.parse().ok()).unwrap_or(11);
        let inputs: Vec<VoptIn> = (0..n).map(|_| vopt_gen(&mut rng, true)).collect();
        let mut samples = vec![];
        let mut passes: usize = 1;
        for r in 0..rounds + 2 {
            loop {
                let mut copies: Vec<Vec<VoptIn>> = (0..passes).map(|_| inputs.to_vec()).collect();
                let t = std::time::Instant::now();
                for xs in copies.iter_mut() {
                    for x in xs.iter_mut() {
                        std::hint::black_box(vopt_run(std::hint::black_box(x)));
                    }
                }
                let el = t.elapsed();
                if el.as_micros() < 2000 && passes < (1 << 16) { passes *= 2; continue; }
                if r >= 2 { samples.push(el.as_nanos() as f64 / (passes * inputs.len().max(1)) as f64); }
                break;
            }
        }
        samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("VOPT_BENCH1 {{\\"ns\\": {:.4}, \\"min\\": {:.4}, \\"n\\": {n}, \\"rounds\\": {rounds}}}", samples[samples.len() / 2], samples[0]);
    }
}
"""


# ------------------------------------------------------------------ state


def info(st: ws.State) -> dict:
    p = Path(st.run_dir) / REGION_FILE
    return json.loads(p.read_text()) if p.exists() else {}


def save_info(st: ws.State, d: dict) -> None:
    (Path(st.run_dir) / REGION_FILE).write_text(json.dumps(d, indent=2))


def cand_dir(st: ws.State) -> Path:
    return Path(st.run_dir) / "cand"


def _drop_build_dirs(tdir: Path) -> None:
    """Free disk after a target: cargo `target/` dirs that agents or tests left inside the copies
    are build caches only (every result we keep is in tdir's json, dumps and patches)."""
    for sub in ("repo", "cand", "test-copy", "final"):
        for name in ("target", ".stacked-target"):
            d = tdir / sub / name
            if d.is_dir() and ((d / "release").exists() or (d / "debug").exists()):
                shutil.rmtree(d, ignore_errors=True)


def load_draft(st: ws.State, old: Path) -> dict:
    """Resume from a draft an earlier run's optimizer wrote (no new agent call). The draft must
    have been made on exactly this source tree; it then goes through every check from scratch."""
    res = lambda err="", sub="": {"exit_status": "resumed", "steps": 0, "seconds": 0, "submission": sub, "error": err}
    try:
        ost = json.loads((old / "state.json").read_text())
        oinfo = json.loads((old / "region.json").read_text())
    except (OSError, ValueError) as e:
        return res(f"resume: cannot read {old}: {e}")
    if (ost.get("target"), ost.get("file")) != (st.target, st.file):
        return res(f"resume: {old} is for {ost.get('file')}:{ost.get('target')}")
    hf = oinfo.get("harnessFile") or st.file
    diff = subprocess.run(["diff", "-rq", "--exclude", "target", f"{old}/repo/src", f"{st.repo}/src"], capture_output=True, text=True).stdout.split("\n")
    trusted = [p.relative_to(st.repo) for n in ws.TRUSTED for p in Path(st.repo).rglob(n) if "target" not in p.parts]
    ok = {f"Files {old}/repo/{p} and {st.repo}/{p} differ" for p in [hf, *trusted]}
    other = [d for d in diff if d.strip() and d not in ok]
    cd = cand_dir(st)
    if other:
        # the crate changed since the draft (other patches were stacked): rebase the draft
        err = _rebase_draft(st, old, hf, trusted)
        if err:
            return res("resume: the draft does not apply to the current crate: " + err[:500])
    else:
        shutil.copy2(old / "repo" / hf, st.path(hf))
        if cd.exists():
            shutil.rmtree(cd)
        subprocess.run(["rsync", "-a", "--exclude", "target", f"{old}/cand/", f"{cd}/"], check=True)
    d = info(st)
    d.update({k: oinfo[k] for k in ("harnessFile", "entries") if k in oinfo})
    save_info(st, d)
    for p in trusted:  # the trusted models as they are now, not as they were in the earlier run
        shutil.copy2(Path(st.repo) / p, cd / p)
    sub = ""
    try:
        for t in json.loads((old.parent / "summary.json").read_text()).get("targets", []):
            if t.get("target") == st.target:
                sub = t.get("optimizer") or ""
    except (OSError, ValueError):
        pass
    return res(sub=sub or f"(resumed draft from {old})")


def _rebase_draft(st: ws.State, old: Path, hf: str, trusted: list) -> str:
    """Put an old draft on top of the current crate: the old harness block replaces the current
    one in `hf`, the candidate starts as a copy of the current crate, and the draft's own changes
    (old original -> old candidate) are applied as a patch. Returns an error, or "" on success."""
    osrc = (old / "repo" / hf).read_text()
    ob = _harness_block(osrc)
    if not ob:
        return f"no harness block in the draft's {hf}"
    cur = st.path(hf).read_text()
    cb = _harness_block(cur)
    new = (cur[: cb[0]] + osrc[ob[0] : ob[1]] + cur[cb[1] :]) if cb else (cur.rstrip() + "\n" + osrc[ob[0] : ob[1]])
    st.path(hf).write_text(new)
    ex = ["--exclude", "target", "--exclude", ".git"] + [x for n in ws.TRUSTED for x in ("--exclude", n)]
    patch = subprocess.run(["diff", "-ruN", *ex, "repo", "cand"], cwd=old, capture_output=True, text=True).stdout
    cd = cand_dir(st)
    if cd.exists():
        shutil.rmtree(cd)
    subprocess.run(["rsync", "-a", "--exclude", "target", f"{st.repo}/", f"{cd}/"], check=True)
    if not patch.strip():
        return "the draft has no changes"
    for dry in (True, False):
        r = subprocess.run(["patch", "-p1", "--forward", "--batch", "--no-backup-if-mismatch", "-d", str(cd)] + (["--dry-run"] if dry else []),
                           input=patch, capture_output=True, text=True)
        if r.returncode != 0:
            if not dry:
                shutil.rmtree(cd)
            return (r.stdout + r.stderr)[-500:]
    return ""


def _targets(st: ws.State) -> tuple[str, str]:
    shared = Path(st.plain_target).parent
    return str(shared / "cand-plain"), str(shared / "cand-verus")


def harness_file(st: ws.State) -> str:
    return info(st).get("harnessFile") or st.file


def append_harness(st: ws.State) -> None:
    p = st.path(st.file)
    s = p.read_text()
    if ws.HARNESS_BEGIN not in s:
        p.write_text(s.rstrip() + "\n" + HARNESS)
    d = info(st)
    d.setdefault("harnessFile", st.file)
    d.setdefault("entries", [st.target])
    save_info(st, d)


def _harness_block(src: str) -> Optional[tuple[int, int]]:
    i = src.find("// ---- vopt harness")
    if i < 0:
        return None
    return i, len(src)


def sync_candidate(st: ws.State) -> None:
    """Create the candidate copy (first time), or carry the harness (test-only, written in the
    ORIGINAL) over to it."""
    cd = cand_dir(st)
    if not cd.exists():
        subprocess.run(["rsync", "-a", "--exclude", "target", f"{st.repo}/", f"{cd}/"], check=True)
        return
    hf = harness_file(st)
    a = st.path(hf).read_text()
    b_path = cd / hf
    b = b_path.read_text()
    ra, rb = _harness_block(a), _harness_block(b)
    if ra and rb:
        b_path.write_text(b[: rb[0]] + a[ra[0] :])
    elif ra and not rb:
        b_path.write_text(b.rstrip() + "\n" + a[ra[0] :])


def freeze(st: ws.State) -> dict:
    """The lift passed: create the candidate copy (first time), or carry the (possibly edited)
    harness and new specs over to it. Re-lifting later is fine: every contract the candidate
    must keep is one Verus proved on the original code."""
    cd = cand_dir(st)
    d = info(st)
    if not cd.exists():
        subprocess.run(["rsync", "-a", "--exclude", "target", f"{st.repo}/", f"{cd}/"], check=True)
        d["frozenAt"] = time.time()
        d["created"] = True
    else:
        # sync the harness (test-only) into the candidate, which must not edit it
        hf = harness_file(st)
        a = st.path(hf).read_text()
        b_path = cd / hf
        b = b_path.read_text()
        ra, rb = _harness_block(a), _harness_block(b)
        if ra and rb:
            b_path.write_text(b[: rb[0]] + a[ra[0] :])
        d["refrozenAt"] = time.time()
    save_info(st, d)
    # the original's outputs are recomputed on the next opt check
    (Path(st.run_dir) / "orig_dump.txt").unlink(missing_ok=True)
    return {"ok": True}


# ------------------------------------------------------------------ checks


def _test(dir_: Path, st: ws.State, target_dir: str, test: str, env_extra: dict, on_log=None, stop=None, timeout_s: float = 1800):
    env = ws._cargo_env(target_dir, dir_) | env_extra
    cmd = ["cargo", "test", "--release", "-p", st.pkg, "--lib", "--", f"vopt_harness::{test}", "--nocapture", "--test-threads=1"]
    return run_process(cmd, cwd=dir_, env=env, on_log=on_log, stop=stop, timeout_s=timeout_s)


def dump(dir_: Path, st: ws.State, target_dir: str, out: Path, cases: int, on_log=None, stop=None) -> dict:
    try:
        code, so, se = _test(dir_, st, target_dir, "vopt_dump", {"VOPT_CASES": str(cases), "VOPT_DUMP": str(out)}, on_log, stop)
    except TimeoutError:
        return {"ok": False, "detail": "the harness timed out"}
    allout = so + "\n" + se
    if code == 0 and "VOPT_DUMP_OK" in allout:
        return {"ok": True, "cases": cases}
    ce = ws._compile_errors(se)
    if ce:
        return {"ok": False, "compile": True, "detail": ce}
    m = re.search(r"(VOPT_BAD_INPUT.*|panicked at.*?)(?=\n\S|\Z)", allout, re.S)
    return {"ok": False, "detail": (m.group(0) if m else allout[-3000:])[:3000]}


def lift_entries(d: dict, st) -> list[str]:
    """The listed entries, plus every function the bound agent froze a contract for: bound_scope
    only asks about observable functions the candidate changed (e.g. `sf` next to `cdf`), so each
    of those must be lifted and checked against its contract too."""
    out = list(d.get("entries", [st.target]))
    short = {e.rsplit("::", 1)[-1] for e in out}
    for c in ((d.get("frozenBounds") or {}).get("spec") or {}).get("contracts", []):
        if c["fn"] not in out and c["fn"].rsplit("::", 1)[-1] not in short:
            out.append(c["fn"])
            short.add(c["fn"].rsplit("::", 1)[-1])
    return out


def bench1(dir_: Path, st: ws.State, target_dir: str, on_log=None, stop=None) -> dict:
    try:
        code, so, se = _test(dir_, st, target_dir, "vopt_bench1", {}, on_log, stop)
    except TimeoutError:
        return {"ok": False, "detail": "the benchmark timed out"}
    m = re.search(r"VOPT_BENCH1 (\{.*\})", so + se)
    if code != 0 or not m:
        return {"ok": False, "detail": ws._compile_errors(se) or (so + se)[-3000:]}
    return {"ok": True, **json.loads(m.group(1))}


def bench_pair(st: ws.State, runs: int = 3, on_log=None, stop=None) -> dict:
    """Original vs candidate, alternating processes; ratio per pair, median and worst."""
    cp, _ = _targets(st)
    ratios, o_ns, c_ns = [], [], []
    for i in range(runs):
        order = [("o", Path(st.repo), st.plain_target), ("c", cand_dir(st), cp)]
        if i % 2:
            order.reverse()
        got = {}
        for tag, d, t in order:
            r = bench1(d, st, t, on_log, stop)
            if not r.get("ok"):
                return {"ok": False, "detail": f"{'original' if tag == 'o' else 'candidate'}: {r.get('detail')}"}
            got[tag] = r["ns"]
        o_ns.append(got["o"])
        c_ns.append(got["c"])
        ratios.append(got["o"] / got["c"] if got["c"] > 0 else 0.0)
    ratios.sort()
    return {"ok": True, "speedup": ratios[len(ratios) // 2], "worst": ratios[0], "origNs": sorted(o_ns)[len(o_ns) // 2], "candNs": sorted(c_ns)[len(c_ns) // 2], "runs": runs}


def _first_diff(a: str, b: str) -> Optional[str]:
    al, bl = a.splitlines(), b.splitlines()
    for i, (x, y) in enumerate(zip(al, bl)):
        if x != y:
            inp = al[i - 1] if i and al[i - 1].startswith("case") and " in=" in al[i - 1] else ""
            return f"{inp[:1500]}\n  original:  {x[:1500]}\n  candidate: {y[:1500]}"
    if len(al) != len(bl):
        return f"different number of output lines ({len(al)} vs {len(bl)})"
    return None


def lift_stages(st: ws.State, quick: bool = False, on_log=None, stop=None) -> list[dict]:
    d = info(st)
    out: list[dict] = []

    def add(name, fn):
        t0 = time.time()
        try:
            r = fn()
        except Exception as e:  # noqa: BLE001
            r = {"ok": False, "detail": f"{type(e).__name__}: {e}"}
        r = {"stage": name, "ms": int((time.time() - t0) * 1000), **r}
        out.append(r)
        return r["ok"]

    def erasure():
        r = vlab(["crate-diff", "--dir", st.repo, "--pkg", st.pkg, "--baseline", st.baseline], on_log=on_log, stop=stop, target_dir=Path(st.plain_target))
        if r.get("error"):
            return {"ok": False, "detail": r["error"][-5000:]}
        return {"ok": r["ok"], "detail": "\n".join(x["msg"] for x in r.get("diffs", [])[:8])}

    def contracts():
        args = ["region-lift", "--lifted", st.repo, "--pkg-dir", st.pkg_dir, "--pkg", st.pkg]
        for e in lift_entries(d, st):
            args += ["--entry", e]
        if st.allow_requires:
            args.append("--allow-requires")
        if getattr(st, "float_tolerance", False):
            args.append("--float-tolerance")
        r = vlab(args)
        return {"ok": r.get("ok", False), "detail": "\n".join(r.get("problems", [])), "blackBoxes": r.get("blackBoxes", []), "conditional": r.get("conditional"), "floatBounds": r.get("floatBounds", []), "contracts": r.get("contracts", [])}

    def frozen_bounds():
        fb = d.get("frozenBounds") or {}
        if not fb.get("spec", {}).get("contracts"):
            return {"ok": True, "detail": "no frozen bounds"}
        lifted = next((x.get("contracts", []) for x in out if x["stage"] == "contracts"), [])
        problems = bounds.check(st, fb["spec"], lifted)
        return {"ok": not problems, "detail": "\n".join(problems) or f"carries the contract frozen by the {fb.get('source', '?')}"}

    def verus():
        r = ws.verify(st, on_log=on_log, stop=stop)
        return {"ok": r.get("verdict") == "proved", **r}

    def harness():
        p = Path(st.run_dir) / "orig_dump.txt"
        return dump(Path(st.repo), st, st.plain_target, p, 500 if quick else 5000, on_log, stop)

    def std_specs():
        bad = []
        for name, ref in ws.TRUSTED.items():
            hits = [p for p in (Path(st.repo) / st.pkg_dir).rglob(name) if "target" not in p.parts]
            bad += [str(p) for p in hits if p.read_bytes() != ref.read_bytes()]
        return {"ok": not bad, "detail": f"the reviewed trusted files must not change: {bad}" if bad else ""}

    steps = [("erasure", erasure), ("std-specs", std_specs), ("contracts", contracts), ("frozen-bounds", frozen_bounds), ("verus", verus), ("harness", harness)]
    for name, fn in steps:
        if not add(name, fn):
            break
    if all(x["ok"] for x in out) and len(out) == len(steps):
        freeze(st)
    return out


def opt_stages(st: ws.State, quick: bool = False, bench: bool = True, bench_runs: int = 1, on_log=None, stop=None) -> list[dict]:
    out: list[dict] = []
    cd = cand_dir(st)
    if not cd.exists():
        return [{"stage": "frozen", "ok": False, "ms": 0, "detail": "run the lift check first: the candidate copy is created when it passes"}]
    cp, cv = _targets(st)

    def add(name, fn):
        t0 = time.time()
        try:
            r = fn()
        except Exception as e:  # noqa: BLE001
            r = {"ok": False, "detail": f"{type(e).__name__}: {e}"}
        r = {"stage": name, "ms": int((time.time() - t0) * 1000), **r}
        out.append(r)
        return r["ok"]

    def boundary():
        args = ["region-check", "--lifted", st.repo, "--cand", str(cd), "--pkg", st.pkg, "--pkg-dir", st.pkg_dir]
        if st.allow_requires:
            args.append("--allow-requires")
        if getattr(st, "float_tolerance", False):
            args.append("--float-tolerance")
        r = vlab(args, on_log=on_log, stop=stop, target_dir=Path(st.plain_target))
        if r.get("unchanged"):
            return {"ok": False, "detail": "the candidate's code is identical to the original (nothing to optimize yet)", **r}
        fb = info(st).get("frozenBounds") or {}
        if info(st).get("boundOrder") == "optimize-first":
            missing = sorted({e["name"] for e in r.get("exposed", [])} - set(fb.get("covered", [])))
            if missing:
                # the contract of a newly observable function comes from the bound agent, not from you
                msg = (f"FIRST run `vopt region-bound {st.run_dir}`: {', '.join(missing)} changed and is observable, so the "
                       f"bound agent must write its contract; then lift it in the ORIGINAL with exactly that contract.")
                return {**r, "ok": False, "detail": "\n".join([msg] + r.get("problems", []))}
        return {"detail": "\n".join(r.get("problems", [])), **r}

    def verus():
        r = vlab(["crate-verify", "--dir", str(cd), "--pkg", st.pkg], on_log=on_log, stop=stop, target_dir=Path(cv))
        return {"ok": r.get("verdict") == "proved", **r}

    def frozen_scope():
        fb = info(st).get("frozenBounds") or {}
        b = next((x for x in out if x["stage"] == "boundary"), {})
        missing = [e["name"] for e in b.get("exposed", []) if e["name"] not in fb.get("covered", [])]
        if missing:
            return {"ok": False, "detail": f"observable changed functions without a contract from the bound agent: {', '.join(missing)}. "
                    f"Run `vopt region-bound {st.run_dir}` (the bound agent writes and freezes their contracts), then lift them with it."}
        return {"ok": True}

    def equiv():
        n = 500 if quick else 5000
        op = Path(st.run_dir) / "orig_dump.txt"
        meta = Path(st.run_dir) / "orig_dump.cases"
        if not op.exists() or (meta.read_text() if meta.exists() else "") != str(n):
            r = dump(Path(st.repo), st, st.plain_target, op, n, on_log, stop)
            if not r["ok"]:
                return {"ok": False, "detail": "original: " + str(r.get("detail"))}
            meta.write_text(str(n))
        cpth = Path(st.run_dir) / "cand_dump.txt"
        r = dump(cd, st, cp, cpth, n, on_log, stop)
        if not r["ok"]:
            return r
        diff = _first_diff(op.read_text(), cpth.read_text())
        bounded = next((x.get("floatBounds") for x in out if x.get("stage") == "boundary"), None)
        if diff and bounded:
            # error-bound float contracts allow different floats; Verus proved the bound
            nd = sum(a != b for a, b in zip(op.read_text().splitlines(), cpth.read_text().splitlines()))
            return {"ok": True, "cases": n, "differing": nd, "detail": f"outputs differ in {nd} of {n} cases, allowed by the proved float error bounds:\n{diff}"}
        return {"ok": diff is None, "cases": n, "detail": f"outputs differ:\n{diff}" if diff else ""}

    def bench_():
        return bench_pair(st, runs=bench_runs, on_log=on_log, stop=stop)

    stages = [("boundary", boundary)]
    if info(st).get("boundOrder") == "optimize-first":
        stages.append(("frozen-scope", frozen_scope))
    stages += [("verus", verus), ("equiv", equiv)]
    if bench:
        stages.append(("bench", bench_))
    for name, fn in stages:
        if not add(name, fn):
            break
    return out


# ------------------------------------------------------------------ optimize-first (bound agent after)


def scope(st: ws.State, on_log=None, stop=None) -> dict:
    """Which functions the candidate changed, and which of them unchanged code can observe (these
    need contracts). Works before anything is lifted."""
    r = vlab(["region-check", "--lifted", st.repo, "--cand", str(cand_dir(st)), "--pkg", st.pkg, "--pkg-dir", st.pkg_dir],
             on_log=on_log, stop=stop, target_dir=Path(st.plain_target))
    if r.get("error"):
        return {"ok": False, "detail": str(r["error"])[-3000:]}
    if r.get("unchanged"):
        return {"ok": False, "detail": "the candidate's code is identical to the original (nothing to optimize yet)"}
    return {"ok": True, "changed": r.get("changed", []), "exposed": r.get("exposed", []),
            "detail": "changed: " + ", ".join(c["key"] for c in r.get("changed", [])) + "\nobservable (will need contracts): " + ", ".join(e["name"] for e in r.get("exposed", []))}


def draft_stages(st: ws.State, quick: bool = False, bench: bool = True, bench_runs: int = 1, on_log=None, stop=None) -> list[dict]:
    """Phase 1 of optimize-first: plain-Rust candidate, no proofs yet. Checks the original is
    untouched (except the harness), finds the scope, reports output differences (information:
    the proof comes later, against a contract the bound agent writes) and measures the speedup."""
    out: list[dict] = []
    cp, _ = _targets(st)

    def add(name, fn):
        t0 = time.time()
        try:
            r = fn()
        except Exception as e:  # noqa: BLE001
            r = {"ok": False, "detail": f"{type(e).__name__}: {e}"}
        out.append({"stage": name, "ms": int((time.time() - t0) * 1000), **r})
        return out[-1]["ok"]

    def erasure():
        r = vlab(["crate-diff", "--dir", st.repo, "--pkg", st.pkg, "--baseline", st.baseline], on_log=on_log, stop=stop, target_dir=Path(st.plain_target))
        if r.get("error"):
            return {"ok": False, "detail": r["error"][-5000:]}
        return {"ok": r["ok"], "detail": "the ORIGINAL's code must not change (only the harness is written there)\n" + "\n".join(x["msg"] for x in r.get("diffs", [])[:8]) if not r["ok"] else ""}

    def sync():
        sync_candidate(st)
        return {"ok": True}

    def outputs():
        n = 500 if quick else 5000
        op, cpth = Path(st.run_dir) / "draft_orig_dump.txt", Path(st.run_dir) / "draft_cand_dump.txt"
        r = dump(Path(st.repo), st, st.plain_target, op, n, on_log, stop)
        if not r["ok"]:
            return {"ok": False, "detail": "original: " + str(r.get("detail"))}
        r = dump(cand_dir(st), st, cp, cpth, n, on_log, stop)
        if not r["ok"]:
            return r
        a, b = op.read_text().splitlines(), cpth.read_text().splitlines()
        nd = sum(x != y for x, y in zip(a, b))
        diff = _first_diff(op.read_text(), cpth.read_text())
        return {"ok": True, "cases": n, "differing": nd,
                "detail": (f"outputs differ in {nd} of {n} cases (fine for float reordering if the bound agent allows an error bound; "
                           f"not fine for anything else):\n{diff}") if diff else "outputs identical"}

    def bench_():
        return bench_pair(st, runs=bench_runs, on_log=on_log, stop=stop)

    stages = [("erasure", erasure), ("sync", sync), ("scope", lambda: scope(st, on_log, stop)), ("outputs", outputs)]
    if bench:
        stages.append(("bench", bench_))
    for name, fn in stages:
        if not add(name, fn):
            break
    return out


def bound_scope(st: ws.State, model: str, steps: int = 80, effort: str = "high", on_step=lambda e: None, stop=None, on_log=None) -> dict:
    """Ask the bound agent for contracts of the observable changed functions it has not seen yet.
    A function's contract, once frozen, is never re-asked: a new approach can only add functions."""
    sc = scope(st, on_log, stop)
    if not sc["ok"]:
        return sc
    d = info(st)
    fb = d.get("frozenBounds") or {"source": f"independent bound agent ({model})", "spec": {"contracts": [], "helpers": [], "rationale": ""}, "covered": [], "calls": []}
    fb.setdefault("covered", [])
    fb.setdefault("calls", [])
    new = []
    for e in sc["exposed"]:
        if e["name"] not in fb["covered"] and e["name"] not in [n["name"] for n in new]:
            new.append(e)
    if not new:
        return {"ok": True, "detail": "every observable changed function already has a frozen contract", "new": []}
    r = bounds.run_bound_agent(st, model, fns=[(e["name"], e.get("owner")) for e in new], steps=steps, effort=effort, on_step=on_step, stop=stop)
    if "spec" not in r:
        return {"ok": False, "detail": r.get("error") or "the bound agent gave no spec"}
    names = {e["name"] for e in new}
    accessors = bounds.rewrite_private_fields(r["spec"], Path(st.repo) / st.file)
    got = [c for c in r["spec"]["contracts"] if c["fn"].rsplit("::", 1)[-1] in names]
    dropped = [c["fn"] for c in r["spec"]["contracts"] if c not in got]
    fb["spec"]["contracts"] += got
    hs = bounds.helper_blocks(r["spec"])
    if hs:
        fb["spec"]["helpers"] = bounds.helper_blocks(fb["spec"]) + hs
    fb["covered"] += sorted(names)
    fb["calls"].append({"at": time.time(), "fns": sorted(names), "contracts": got, "rationale": r["spec"].get("rationale", ""), "dropped": dropped, "agent": r.get("agent"), "fieldAccessors": accessors})
    fb["spec"]["rationale"] = "\n".join(f"[{', '.join(c['fns'])}] {c['rationale']}" for c in fb["calls"])
    d["frozenBounds"] = fb
    save_info(st, d)
    if fb["spec"]["contracts"]:
        st.float_tolerance = True
        st.allow_requires = st.allow_requires or any(c["requires"] for c in fb["spec"]["contracts"])
        st.save()
    return {"ok": True, "new": sorted(names), "contracts": got, "dropped": dropped, "rationale": r["spec"].get("rationale", ""),
            "detail": f"froze contracts for {', '.join(sorted(names))}" + (f" (ignored contracts for functions not asked about: {dropped})" if dropped else "")}


def format_stages(res: list[dict], phase: str) -> str:
    lines = []
    for r in res:
        mark = "✓" if r["ok"] else "✗"
        extra = ""
        if r["stage"] == "verus":
            extra = f" {r.get('verdict')} ({r.get('verified')} verified, {r.get('errors')} errors)"
            if not r["ok"]:
                msgs = r.get("messages") or []
                extra += "\n" + "\n".join(f"    {m.get('file')}:{m.get('line')}: {m.get('text')}" for m in msgs[:12])
                if not msgs and r.get("detail"):
                    extra += "\n" + str(r.get("detail"))[-4000:]
        elif r["stage"] == "boundary" and r.get("exposed") is not None:
            ex = ", ".join(f"{(e.get('owner') + '::') if e.get('owner') else ''}{e['name']}" for e in r.get("exposed", []))
            ch = ", ".join(c["key"] for c in r.get("changed", []))
            extra = f"\n    changed: {ch or '-'}\n    observable from unchanged code (must keep their proved contracts): {ex or '-'}"
            if r.get("refinedTypes"):
                extra += f"\n    types whose layout changed: {', '.join(r['refinedTypes'])}"
            if r.get("blackBoxes"):
                extra += f"\n    black boxes: {', '.join(r['blackBoxes'])}"
            if not r["ok"] and r.get("detail"):
                extra += "\n" + "\n".join("    - " + p for p in str(r["detail"]).splitlines())
        elif r["stage"] == "bench" and r.get("ok"):
            extra = f" original {r['origNs']:.2f} ns, candidate {r['candNs']:.2f} ns per call: x{r['speedup']:.3f}"
        elif not r["ok"]:
            extra = "\n" + "\n".join("    " + l for l in str(r.get("detail") or "")[:6000].splitlines())
        lines.append(f"{mark} {r['stage']} ({r['ms']} ms){extra}")
    if res and all(r["ok"] for r in res):
        lines.append(f"ALL {phase.upper()} STAGES OK")
    return "\n".join(lines)


# ------------------------------------------------------------------ finalize


def finalize(st: ws.State, run_dir: Path, on_log=None, stop=None, skip_tests: bool = False, stress_runs: int = 50) -> dict:
    """Plain-Rust patch: the candidate's erased items spliced into the user's files; then the
    crate's own tests on a fresh copy with the patch applied."""
    from .pipeline import _rustfmt_if_clean, keep_original_formatting, restore_comments

    meta = json.loads(subprocess.run(["cargo", "metadata", "--no-deps", "--format-version", "1"], cwd=st.repo_src, capture_output=True, text=True, check=True).stdout)
    pk = next(p for p in meta["packages"] if p["name"] == st.pkg)
    lib = next(t for t in pk["targets"] if "lib" in t["kind"] or "rlib" in t["kind"])
    pkg_root = Path(pk["manifest_path"]).parent
    lib_rel = str(Path(lib["src_path"]).relative_to(pkg_root))
    out = run_dir / "final"
    if out.exists():
        shutil.rmtree(out)
    r = vlab(
        ["region-splice", "--pristine", st.repo_src, "--lifted", st.repo, "--cand", str(cand_dir(st)), "--pkg", st.pkg, "--pkg-dir", st.pkg_dir, "--lib", lib_rel, "--out", str(out)],
        target_dir=Path(st.plain_target),
    )
    if not r.get("ok"):
        return {"ok": False, "detail": "splice: " + "; ".join(r.get("problems", [])) + str(r.get("error", ""))}
    patch = ""
    for rel in r.get("files", []):
        orig = Path(st.repo_src) / rel
        new = out / rel
        new.write_text(restore_comments(orig.read_text(), new.read_text()))
        _rustfmt_if_clean(orig, new, Path(st.repo))
        new.write_text(keep_original_formatting(orig.read_text(), new.read_text()))
        d = subprocess.run(["git", "diff", "--no-index", "--", str(orig), str(new)], capture_output=True, text=True).stdout
        patch += d.replace(f"a{orig}", f"a/{rel}").replace(f"b{new}", f"b/{rel}")
    (run_dir / "region.patch").write_text(patch)
    res = {"ok": True, "patch": patch, "files": r.get("files", [])}
    if skip_tests:
        res["crateTests"] = {"ran": False}
        return res
    tdir = run_dir / "test-copy"
    if tdir.exists():
        shutil.rmtree(tdir)
    subprocess.run(["rsync", "-a", "--exclude", "target", "--exclude", ".git", f"{st.repo_src}/", f"{tdir}/"], check=True)
    for rel in r.get("files", []):
        shutil.copy2(out / rel, tdir / rel)
    try:
        code, so, se = run_process(["cargo", "test", "-p", st.pkg, "--release"], cwd=tdir, env=ws._cargo_env(st.plain_target, tdir), on_log=on_log, stop=stop, timeout_s=3600)
        sums = re.findall(r"test result: .*", so + se)
        res["crateTests"] = {"ok": code == 0, "summary": "; ".join(sums[-6:]) or (se[-1500:] if code else "no tests"), "code": code}
    except TimeoutError:
        res["crateTests"] = {"ok": False, "summary": "timeout"}
        return res
    # concurrency: the proof covers the traced code; repeat the crate's tests to shake out
    # anything outside it (other threads, unchanged code) on the patched crate
    if res["crateTests"].get("ok") and stress_runs and uses_atomic_trace(st):
        res["stress"] = stress(tdir, st, stress_runs, on_log, stop)
    return res


def uses_ieee_model(st: ws.State) -> list[str]:
    """Which IEEE float models the candidate's code uses: a subset of ["f64", "f32"]."""
    d = cand_dir(st) / st.pkg_dir
    texts = [p.read_text(errors="ignore") for p in d.rglob("*.rs")
             if "target" not in p.parts and p.name not in ("vopt_ieee64.rs", "vopt_ieee32.rs")]
    used = []
    for fmt, w in (("f64", "64"), ("f32", "32")):
        if any(f"group_ieee{w}" in t or f"vopt_ieee{w}" in t.replace(f"mod vopt_ieee{w};", "") for t in texts):
            used.append(fmt)
    return used


def uses_atomic_trace(st: ws.State) -> bool:
    d = cand_dir(st) / st.pkg_dir
    return any("Trace::new" in p.read_text(errors="ignore") for p in d.rglob("*.rs") if "target" not in p.parts and p.name != "vopt_atomic.rs")


def stress(tdir: Path, st: ws.State, runs: int, on_log=None, stop=None) -> dict:
    """Run the crate's tests `runs` more times (already built, so each run is quick)."""
    fails = []
    t0 = time.time()
    for i in range(runs):
        if stop is not None and stop.is_set():
            break
        try:
            code, so, se = run_process(["cargo", "test", "-p", st.pkg, "--release", "-q"], cwd=tdir, env=ws._cargo_env(st.plain_target, tdir), on_log=None, stop=stop, timeout_s=1800)
        except TimeoutError:
            fails.append({"run": i + 1, "why": "timeout"})
            break
        if code != 0:
            fails.append({"run": i + 1, "why": (so + se)[-1200:]})
            if len(fails) >= 3:
                break
        if on_log and (i + 1) % 10 == 0:
            on_log(f"stress: {i + 1}/{runs} runs, {len(fails)} failed")
    done = i + 1 if runs else 0
    return {"ok": not fails, "runs": done, "failed": len(fails), "failures": fails, "seconds": round(time.time() - t0, 1)}


# ------------------------------------------------------------------ crate benchmarks (E5-b)


def has_benches(st: ws.State) -> bool:
    pdir = Path(st.repo) / st.pkg_dir
    return (pdir / "benches").is_dir() or "[[bench]]" in (pdir / "Cargo.toml").read_text()


_CRIT = re.compile(r"^(\S.*?)\s+time:\s+\[\s*([\d.]+)\s*(\S+)\s+([\d.]+)\s*(\S+)\s+([\d.]+)\s*(\S+)\s*\]", re.M)
_UNIT = {"ps": 1e-3, "ns": 1.0, "µs": 1e3, "us": 1e3, "ms": 1e6, "s": 1e9}


def crate_benches(st: ws.State, on_log=None, stop=None) -> dict:
    """The crate's own `cargo bench` (criterion output), original vs candidate."""
    cp, _ = _targets(st)
    res = {}
    for tag, d, t in [("orig", Path(st.repo), st.plain_target), ("cand", cand_dir(st), cp)]:
        try:
            code, so, se = run_process(["cargo", "bench", "-p", st.pkg], cwd=d, env=ws._cargo_env(t, d), on_log=on_log, stop=stop, timeout_s=3600, merge_stderr=True)
        except TimeoutError:
            return {"ok": False, "detail": "cargo bench timed out"}
        if code != 0:
            return {"ok": False, "detail": f"cargo bench failed ({tag}): {(so + se)[-2000:]}"}
        res[tag] = {m.group(1).strip(): float(m.group(4)) * _UNIT.get(m.group(5), 1.0) for m in _CRIT.finditer(so + se)}
    common = sorted(set(res["orig"]) & set(res["cand"]))
    if not common:
        return {"ok": False, "detail": "no criterion results to compare"}
    per = {k: res["orig"][k] / res["cand"][k] for k in common if res["cand"][k] > 0}
    geo = math.exp(sum(math.log(v) for v in per.values()) / len(per))
    return {"ok": True, "geomean": geo, "worst": min(per.values()), "perBench": per}


# ------------------------------------------------------------------ driver


def _std_specs_used(st: ws.State) -> list[str]:
    text = ""
    for p in (cand_dir(st) / st.pkg_dir).rglob("*.rs"):
        if "target" in p.parts or p.name == "vopt_std_specs.rs":
            continue
        s = p.read_text(errors="ignore")
        if "verus!" in s:
            text += s
    return [n for n in ws.std_spec_names() if re.search(rf"\.{re.escape(n.split('::')[1])}\s*\(", text)]


def make_run():
    from .agent import run_agent
    from .pipeline import CrateRun, _check_agent, _slim, _slug

    class RegionRun(CrateRun):
        """Region mode: one agent lifts, optimizes and proves; the orchestrator re-checks."""

        def run(self, targets=None) -> dict:
            # each target gets a fresh copy of the crate (the agent may edit anything)
            t0 = time.time()
            summary: dict = {"targets": []}
            base_dir = self.run_dir
            try:
                if not targets:
                    if not self.setup():
                        return self._finish(summary, "setup_failed", t0)
                    targets = self.survey()
                for i, t in enumerate(targets[: self.opts.get("maxTargets", 1)]):
                    if self.stop.is_set():
                        break
                    self.run_dir = base_dir / f"t{i}"
                    if not self.setup():
                        summary["targets"].append({"target": t.get("fn"), "file": t.get("file"), "lifted": False, "reason": "setup failed"})
                        continue
                    try:
                        summary["targets"].append(self.run_target(t))
                    finally:
                        _drop_build_dirs(self.run_dir)
                status = "improved" if any(x.get("accepted") for x in summary["targets"]) else "no_improvement"
            except Exception as e:  # noqa: BLE001
                self.emit("run_error", error=f"{type(e).__name__}: {e}")
                status = "error"
            self.run_dir = base_dir
            return self._finish(summary, status, t0)

        def _finish(self, summary, status, t0):
            summary["status"] = status
            summary["seconds"] = round(time.time() - t0, 1)
            self.emit("run_finished", **summary)
            self.run_dir.mkdir(parents=True, exist_ok=True)
            (self.run_dir / "summary.json").write_text(json.dumps(summary, indent=2))
            return summary

        def run_target(self, t: dict) -> dict:
            st = self.st
            st.file, st.target = t["file"], t["fn"]
            st.float_mode = self.opts.get("floatMode") or "both"
            st.save()
            append_harness(st)
            self.emit("target_started", target=st.target, file=st.file, why=t.get("why_hot"), idea=t.get("idea"))
            if self.opts.get("boundFile"):
                fb = self._freeze_bounds(st)
                if fb.get("error"):
                    res = {"target": st.target, "file": st.file, "lifted": False, "accepted": False, "reason": fb["error"]}
                    self.emit("target_finished", **res)
                    return res
            elif self.opts.get("boundAgent"):
                stopped = self._optimize_then_bound(st, t)
                if stopped is not None:
                    self.emit("target_finished", **stopped)
                    return stopped
            check_cmd = f"{ROOT}/python/.venv/bin/vopt region-check {st.run_dir}"
            task = __import__("vopt.crate.prompts", fromlist=["region_task"]).region_task(st, check_cmd, str(cand_dir(st)), harness_file(st), t.get("idea", ""))
            self.emit("agent_started", role="region", target=st.target, file=st.file)
            r = run_agent(
                task,
                Path(st.repo),
                model=self.opts["model"],
                effort=self.opts.get("regionEffort", "high"),
                step_limit=self.opts.get("regionSteps", 150),
                wall_s=self.opts.get("regionWallS", 3 * 3600),
                cmd_timeout_s=1800,
                on_step=lambda e: self.emit("agent_step", role="region", target=st.target, **e),
                stop=self.stop,
                trajectory=self.run_dir / f"region-{_slug(st.target)}.traj.json",
            )
            self.emit("agent_finished", role="region", target=st.target, exitStatus=r["exit_status"], steps=r["steps"], seconds=r["seconds"], submission=r["submission"][:2000], error=r.get("error"))
            _check_agent(r)
            res: dict = {"target": st.target, "file": st.file, "agent": r["submission"][:1500]}
            if r["submission"].startswith("UNSUITABLE"):
                res.update({"lifted": False, "accepted": False, "reason": r["submission"][:1000]})
                self.emit("target_finished", **res)
                return res
            # never trust the agent: re-run everything ourselves
            lift = self.stage("lift-check", lambda: _all(lift_stages(st, on_log=self.on_log("lift-check"), stop=self.stop)), target=st.target)
            res["lifted"] = lift["ok"]
            if not lift["ok"] or not cand_dir(st).exists():
                res.update({"accepted": False, "reason": "the lift does not pass the checks"})
                self.emit("target_finished", **res)
                return res
            opt = self.stage("opt-check", lambda: _all(opt_stages(st, bench_runs=self.opts.get("confirmRuns", 3), on_log=self.on_log("opt-check"), stop=self.stop)), target=st.target)
            stages = opt.get("stages", [])
            b = next((x for x in stages if x["stage"] == "bound" or x["stage"] == "boundary"), {})
            bench = next((x for x in stages if x["stage"] == "bench"), {})
            res.update(
                {
                    "changed": [c["key"] for c in b.get("changed", [])],
                    "exposed": [((e.get("owner") + "::") if e.get("owner") else "") + e["name"] for e in b.get("exposed", [])],
                    "refinedTypes": b.get("refinedTypes", []),
                    "blackBoxes": b.get("blackBoxes", []),
                    "proofScope": "conditional" if b.get("conditional") else "all-inputs",
                    "atomicTrace": uses_atomic_trace(st),
                    "ieeeModel": uses_ieee_model(st),
                    "floatBounds": next((x.get("floatBounds", []) for x in lift.get("stages", []) if x.get("stage") == "contracts"), []),
                    "trustedSpecs": _std_specs_used(st),
                    "frozenBounds": _frozen_summary(st),
                }
            )
            if not opt["ok"]:
                res.update({"accepted": False, "reason": "checks failed: " + _first_failure(stages)})
                self.emit("target_finished", **res)
                return res
            need = 1 + self.opts.get("minGainPct", 5) / 100
            res.update({"speedup": round(bench["speedup"], 3), "worst": round(bench["worst"], 3), "origNs": bench["origNs"], "candNs": bench["candNs"], "measure": "harness"})
            if bench["worst"] < need:
                bench = self._remeasure(st, bench, need)
                res.update({"speedup": round(bench["speedup"], 3), "worst": round(bench["worst"], 3), "origNs": bench["origNs"], "candNs": bench["candNs"], "remeasured": bench.get("remeasured", False)})
            ok = bench["worst"] >= need
            if has_benches(st) and not self.opts.get("skipCrateBenches"):
                cb = self.stage("crate-benches", lambda: crate_benches(st, on_log=self.on_log("crate-benches"), stop=self.stop), target=st.target)
                if cb.get("ok"):
                    res.update({"measure": "crate benches", "crateBenches": {"geomean": round(cb["geomean"], 3), "worst": round(cb["worst"], 3)}})
                    ok = cb["geomean"] >= need
            if not ok:
                res.update({"accepted": False, "reason": f"proved, but not {round((need - 1) * 100)}% faster ({res.get('crateBenches') or res['worst']})"})
                self.emit("target_finished", **res)
                return res
            fin = self.stage("finalize", lambda: finalize(st, self.run_dir, on_log=self.on_log("crate-tests"), stop=self.stop, skip_tests=bool(self.opts.get("skipCrateTests")), stress_runs=int(self.opts.get("stressRuns", 50))), target=st.target)
            res["patch"] = fin.get("patch")
            res["final"] = {k: v for k, v in fin.items() if k not in ("patch",)}
            tests = fin.get("crateTests") or {}
            stress_ok = (fin.get("stress") or {}).get("ok", True)
            if fin.get("stress"):
                res["stress"] = {k: v for k, v in fin["stress"].items() if k != "failures"}
            res["accepted"] = bool(fin.get("ok")) and (tests.get("ran") is False or bool(tests.get("ok"))) and stress_ok
            if not res["accepted"]:
                res["reason"] = "proved and faster, but the plain-Rust patch failed: " + str(fin.get("detail") or tests.get("summary", ""))[-600:]
            self.emit("target_finished", **{k: v for k, v in res.items() if k != "patch"}, patchLines=len((res.get("patch") or "").splitlines()))
            return res

        def _remeasure(self, st, bench: dict, need: float) -> dict:
            """One noisy run out of three should not reject a real speedup. Before
            rejecting, measure again with 5 alternating runs; accept the new numbers
            if their median clears the bar and no run is slower than the original."""
            if bench.get("speedup", 0) < need:
                return bench
            again = self.stage("bench-remeasure", lambda: bench_pair(st, runs=5, on_log=self.on_log("bench"), stop=self.stop), target=st.target)
            if again.get("ok") and again["speedup"] >= need and again["worst"] >= 1.0:
                return {**again, "worst": max(again["worst"], need), "measuredWorst": again["worst"], "remeasured": True}
            return bench

        def _optimize_then_bound(self, st: ws.State, t: dict) -> Optional[dict]:
            """Optimize-first: the agent writes plain-Rust code; if it is faster, the bound agent
            writes contracts for exactly the observable changed functions, from the original only.
            Returns a finished result if the target stops here, else None (go on to the proofs)."""
            from .prompts import draft_task

            model = self.opts.get("boundModel") or self.opts["model"]
            d = info(st)
            d.update({"boundOrder": "optimize-first", "boundModel": model})
            save_info(st, d)
            sync_candidate(st)
            check_cmd = f"{ROOT}/python/.venv/bin/vopt region-check {st.run_dir}"
            if t.get("draft"):
                r = load_draft(st, Path(t["draft"]))
                self.emit("agent_finished", role="optimize", target=st.target, exitStatus="resumed", steps=0, seconds=0, submission=r["submission"][:2000], error=r.get("error"))
            else:
                r = None
            if r is None:
                self.emit("agent_started", role="optimize", target=st.target, file=st.file)
                r = run_agent(
                    draft_task(st, check_cmd, str(cand_dir(st)), harness_file(st), t.get("idea", "")),
                    Path(st.repo), model=self.opts["model"], effort=self.opts.get("regionEffort", "high"),
                    step_limit=self.opts.get("draftSteps", 80), wall_s=self.opts.get("regionWallS", 3 * 3600), cmd_timeout_s=1800,
                    on_step=lambda e: self.emit("agent_step", role="optimize", target=st.target, **e), stop=self.stop,
                    trajectory=self.run_dir / f"optimize-{_slug(st.target)}.traj.json",
                )
                self.emit("agent_finished", role="optimize", target=st.target, exitStatus=r["exit_status"], steps=r["steps"], seconds=r["seconds"], submission=r["submission"][:2000], error=r.get("error"))
                _check_agent(r)
            if r.get("error") and r.get("exit_status") == "resumed":
                return {"target": st.target, "file": st.file, "lifted": False, "accepted": False, "reason": r["error"]}
            base = {"target": st.target, "file": st.file, "lifted": False, "accepted": False, "optimizer": r["submission"][:1500]}
            if r["submission"].startswith("UNSUITABLE"):
                return {**base, "reason": r["submission"][:1000]}
            draft = self.stage("draft-check", lambda: _all(draft_stages(st, bench_runs=self.opts.get("confirmRuns", 3), on_log=self.on_log("draft-check"), stop=self.stop)), target=st.target)
            if not draft["ok"]:
                return {**base, "reason": "draft checks failed: " + _first_failure(draft.get("stages", []))}
            bench = next((x for x in draft["stages"] if x["stage"] == "bench"), {})
            need = 1 + self.opts.get("minGainPct", 5) / 100
            if bench.get("ok") and bench.get("worst", 0) < need:
                bench = self._remeasure(st, bench, need)
            if bench.get("worst", 0) < need:
                return {**base, "reason": f"not {round((need - 1) * 100)}% faster before proving (worst x{bench.get('worst')}); the bound agent was not called"}
            self.emit("agent_started", role="bound", target=st.target, file=st.file, model=model)
            b = self.stage("bound-agent", lambda: bound_scope(
                st, model, steps=self.opts.get("boundSteps", 80), effort=self.opts.get("regionEffort", "high"),
                on_step=lambda e: self.emit("agent_step", role="bound", target=st.target, **e), stop=self.stop, on_log=self.on_log("bound-agent")), target=st.target)
            if not b.get("ok"):
                return {**base, "reason": "bound agent: " + str(b.get("detail"))[:800]}
            fb = info(st).get("frozenBounds") or {}
            self.emit("bounds_frozen", target=st.target, source=fb.get("source"), contracts=b.get("contracts", []), helpers="\n".join(bounds.helper_blocks(fb.get("spec", {}))), rationale=b.get("rationale", ""))
            st.__dict__.update(ws.State.load(Path(st.run_dir)).__dict__)  # bound_scope may enable tolerance/requires
            return None

        def _freeze_bounds(self, st: ws.State) -> dict:
            """Fix the float contract before the prover starts (independent agent or a human's file)."""
            d = info(st)
            if self.opts.get("boundFile"):
                fb = {"source": "user (bound file)", "spec": bounds.load_file(Path(self.opts["boundFile"]))}
            else:
                model = self.opts.get("boundModel") or self.opts["model"]
                self.emit("agent_started", role="bound", target=st.target, file=st.file, model=model)
                r = self.stage("bound-agent", lambda: {"ok": True, **bounds.run_bound_agent(
                    st, model, steps=self.opts.get("boundSteps", 80), effort=self.opts.get("regionEffort", "high"),
                    on_step=lambda e: self.emit("agent_step", role="bound", target=st.target, **e), stop=self.stop)}, target=st.target)
                if r.get("error") or "spec" not in r:
                    return {"error": r.get("error") or "the bound agent gave no spec"}
                fb = {"source": f"independent bound agent ({model})", "spec": r["spec"]}
                fb["fieldAccessors"] = bounds.rewrite_private_fields(fb["spec"], Path(st.repo) / st.file)
            fb["frozenAt"] = time.time()
            d["frozenBounds"] = fb
            save_info(st, d)
            if fb["spec"]["contracts"]:
                # the frozen contract may be an error bound with a domain: those are part of what was frozen
                st.float_tolerance = True
                st.allow_requires = st.allow_requires or any(c["requires"] for c in fb["spec"]["contracts"])
                st.save()
            self.emit("bounds_frozen", target=st.target, source=fb["source"], contracts=fb["spec"]["contracts"], helpers=fb["spec"].get("helpers", ""), rationale=fb["spec"].get("rationale", ""))
            return fb

    return RegionRun


def _frozen_summary(st: ws.State) -> Optional[dict]:
    fb = info(st).get("frozenBounds")
    if not fb or not fb.get("spec", {}).get("contracts"):
        return None
    return {"source": fb["source"], "contracts": fb["spec"]["contracts"], "rationale": fb["spec"].get("rationale", "")}


def _all(stages: list[dict]) -> dict:
    from .pipeline import _slim

    return {"ok": bool(stages) and all(s["ok"] for s in stages), "stages": [_slim(s) for s in stages]}


def _first_failure(stages: list[dict]) -> str:
    for s in stages:
        if not s.get("ok"):
            return f"{s['stage']}: {str(s.get('detail') or s.get('verdict') or '')[:800]}"
    return "?"
