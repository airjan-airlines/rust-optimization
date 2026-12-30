"""A scratch copy of a real crate, prepared for Verus, plus the checks crate mode runs on it.

Layout of a crate run (under work/crate-runs/<run id>/):
  repo/            scratch copy of the repository (no target/, no .git)
  state.json       what is being optimized and where (read by `vopt crate-check`)
  baseline.json    rustc's erased expansion of the package before any change
  final/           the result: the pristine files with the proved candidate spliced in

Cargo target dirs are shared by all runs on the same repository (work/.crate-target/<repo>/),
so dependencies and the verified vstd are built once.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Callable, Optional

from ..paths import ROOT
from ..vlab import run_process, vlab

WORK = ROOT / "work"
VSTD_VERSION = "=0.0.0-2026-12-06-0432"
VERUS_DIR = Path.home() / "tools/verus/verus-arm64-macos"
CAND_BEGIN = "// vopt:candidate:begin"
CAND_END = "// vopt:candidate:end"
HARNESS_BEGIN = "// vopt:harness:begin"
HARNESS_END = "// vopt:harness:end"

HARNESS_TEMPLATE = """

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
    // Write here (see the task): VoptIn, VoptOut, vopt_pre, vopt_gen, vopt_orig, vopt_cand.
    // vopt:harness:end

    fn vopt_clip(s: String) -> String { if s.len() > 1500 { format!("{}…", &s[..1500]) } else { s } }

    #[test]
    fn vopt_equiv() {
        let n: usize = std::env::var("VOPT_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(20000);
        let mut rng = VoptRng::new(0x00C0_FFEE);
        for i in 0..n {
            let x: VoptIn = vopt_gen(&mut rng, i % 2 == 0);
            if !vopt_pre(&x) {
                panic!("VOPT_BAD_INPUT case {i}: vopt_gen produced an input that violates the target's requires (vopt_pre): {}", vopt_clip(format!("{:?}", x)));
            }
            let (mut a, mut b) = (x.clone(), x.clone());
            let ra: VoptOut = vopt_orig(&mut a);
            let rb: VoptOut = vopt_cand(&mut b);
            if ra != rb {
                panic!("VOPT_MISMATCH case {i}\\n  input:     {}\\n  original:  {}\\n  candidate: {}",
                    vopt_clip(format!("{:?}", x)), vopt_clip(format!("{:?}", ra)), vopt_clip(format!("{:?}", rb)));
            }
        }
        println!("VOPT_EQUIV {{\\"cases\\": {n}}}");
    }

    fn vopt_time(f: fn(&mut VoptIn) -> VoptOut, inputs: &[VoptIn], reps: usize) -> f64 {
        // Each sample repeats the batch until it lasts >= 1 ms (the clock is coarse), on fresh
        // clones (cloning is not timed) so &mut inputs start from the same state every pass.
        let mut best = f64::MAX;
        let mut passes: usize = 1;
        for _ in 0..reps {
            loop {
                let mut copies: Vec<Vec<VoptIn>> = (0..passes).map(|_| inputs.to_vec()).collect();
                let t = std::time::Instant::now();
                for xs in copies.iter_mut() {
                    for x in xs.iter_mut() {
                        std::hint::black_box(f(std::hint::black_box(x)));
                    }
                }
                let el = t.elapsed();
                if el.as_micros() < 1000 && passes < (1 << 14) {
                    passes *= 2;
                    continue;
                }
                let ns = el.as_nanos() as f64 / (passes * inputs.len().max(1)) as f64;
                if ns < best { best = ns; }
                break;
            }
        }
        best
    }

    #[test]
    fn vopt_bench() {
        let mut rng = VoptRng::new(0x0BE7_C400);
        let n: usize = std::env::var("VOPT_BENCH_N").ok().and_then(|s| s.parse().ok()).unwrap_or(512);
        let rounds: usize = std::env::var("VOPT_BENCH_ROUNDS").ok().and_then(|s| s.parse().ok()).unwrap_or(15);
        let inputs: Vec<VoptIn> = (0..n).map(|_| vopt_gen(&mut rng, true)).collect();
        vopt_time(vopt_orig, &inputs, 3);
        vopt_time(vopt_cand, &inputs, 3);
        let (mut o, mut c) = (vec![], vec![]);
        for r in 0..rounds {
            // alternate the order so drift affects both sides equally
            if r % 2 == 0 {
                o.push(vopt_time(vopt_orig, &inputs, 5));
                c.push(vopt_time(vopt_cand, &inputs, 5));
            } else {
                c.push(vopt_time(vopt_cand, &inputs, 5));
                o.push(vopt_time(vopt_orig, &inputs, 5));
            }
        }
        o.sort_by(|a, b| a.partial_cmp(b).unwrap());
        c.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("VOPT_BENCH {{\\"orig_ns\\": {:.4}, \\"cand_ns\\": {:.4}, \\"orig_min\\": {:.4}, \\"cand_min\\": {:.4}, \\"n\\": {n}, \\"rounds\\": {rounds}}}",
            o[o.len() / 2], c[c.len() / 2], o[0], c[0]);
    }
}
"""


@dataclass
class State:
    repo_src: str
    repo: str
    pkg: str
    pkg_dir: str
    manifest: str
    plain_target: str
    verus_target: str
    baseline: str
    run_dir: str
    file: str = ""  # target file, relative to repo
    target: str = ""  # `name` or `Type::name`
    vstd_path: Optional[str] = None
    allow_requires: bool = False
    float_tolerance: bool = False  # accept float error-bound contracts (human opt-in)
    float_mode: str = "both"  # bound agent: "exact", "bound" or "both" (one contract of each; prover picks)

    @property
    def cand_name(self) -> str:
        if "::" in self.target:
            ty, n = self.target.rsplit("::", 1)
            return f"{ty}::vopt_{n}"
        return f"vopt_{self.target}"

    @property
    def short(self) -> str:
        return self.target.rsplit("::", 1)[-1]

    def path(self, rel: str = "") -> Path:
        return Path(self.repo) / rel if rel else Path(self.repo)

    def save(self) -> None:
        (Path(self.run_dir) / "state.json").write_text(json.dumps(asdict(self), indent=2))

    @staticmethod
    def load(run_dir: Path) -> "State":
        return State(**json.loads((Path(run_dir) / "state.json").read_text()))


def _cargo_env(target_dir: str, src=None) -> dict:
    if src is not None:
        from ..vlab import claim_target
        claim_target(src, target_dir)
    env = dict(os.environ)
    env["CARGO_TARGET_DIR"] = target_dir
    env["CARGO_TERM_COLOR"] = "never"
    env["VERUS_Z3_PATH"] = f"{VERUS_DIR}/./z3"
    return env


def toolchain() -> str:
    """The Rust toolchain Verus is built against (from `verus --version`)."""
    try:
        out = subprocess.run([str(VERUS_DIR / "verus"), "--version"], capture_output=True, text=True, timeout=60).stdout
        m = re.search(r"Toolchain:\s*(\S+)", out)
        if m:
            return m.group(1)
    except Exception:  # noqa: BLE001
        pass
    return "1.100.1-aarch64-apple-darwin"


def add_vstd(manifest: Path, root_manifest: Path, vstd_path: Optional[str]) -> None:
    m = manifest.read_text()
    if not re.search(r"^vstd\s*=", m, re.M):
        dep = f'vstd = "{VSTD_VERSION}"\n'
        if re.search(r"^\[dependencies\]\s*$", m, re.M):
            m = re.sub(r"^\[dependencies\]\s*\n", lambda mm: mm.group(0) + dep, m, count=1, flags=re.M)
        else:
            m = m.rstrip() + "\n\n[dependencies]\n" + dep
    if "[package.metadata.verus]" not in m:
        m = m.rstrip() + "\n\n[package.metadata.verus]\nverify = true\n"
    manifest.write_text(m)
    if vstd_path:
        r = root_manifest.read_text()
        line = f'vstd = {{ path = "{vstd_path}" }}\n'
        if re.search(r"^\[patch\.crates-io\]\s*$", r, re.M):
            r = re.sub(r"^\[patch\.crates-io\]\s*\n", lambda mm: mm.group(0) + line, r, count=1, flags=re.M)
        else:
            r = r.rstrip() + "\n\n[patch.crates-io]\n" + line
        root_manifest.write_text(r)


ROOT_IMPORT = "#[allow(unused_imports)]\nuse vstd::prelude::*; // vopt: Verus needs the crate root to import vstd\n"


def import_vstd(lib_rs: Path, edition: str = "2021") -> None:
    """Verus requires the crate root to import vstd. Insert it after the inner attributes and
    inner doc comments (a `use` item does not change the compiled code). Edition 2015 crates
    also need `extern crate vstd;`, since extern-prelude paths only exist from 2018 on."""
    s = lib_rs.read_text()
    if "use vstd::prelude::*; // vopt" in s:
        return
    lines = s.splitlines(keepends=True)
    i, depth = 0, 0
    # skip leading comments, blank lines, inner attributes (possibly multi-line) and //! docs
    while i < len(lines):
        t = lines[i].strip()
        if depth > 0:
            depth += t.count("[") - t.count("]")
            i += 1
            continue
        if t.startswith("#![") :
            depth = t.count("[") - t.count("]")
            i += 1
            continue
        if t.startswith("///") and not t.startswith("////"):
            break  # an outer doc comment belongs to the next item: insert before it
        if t.startswith("/**") and not t.startswith("/**/"):
            break
        if t == "" or t.startswith("//"):
            i += 1
            continue
        if t.startswith("/*"):
            while i < len(lines) and "*/" not in lines[i]:
                i += 1
            i += 1
            continue
        break
    lines.insert(i, ROOT_IMPORT)
    if edition == "2015":
        lines.insert(i, "extern crate vstd; // vopt: edition 2015 has no extern prelude\n")
        if not re.search(r"^\s*extern\s+crate\s+core\s*;|^\s*#!\[no_std\]", s, re.M):
            lines.insert(i, "extern crate core; // vopt: Verus's macros name ::core\n")
    lib_rs.write_text("".join(lines))


STD_SPECS = Path(__file__).with_name("std_specs.rs")


def std_spec_names() -> list[str]:
    """Function paths the reviewed std spec file specifies, e.g. `i64::rem_euclid`."""
    import re as _re

    text = STD_SPECS.read_text()
    plain = [f"{t}::{m}" for t, m in _re.findall(r"assume_specification\[<(\w+)>::(\w+)\]", text)]
    generic = [f"{t}::{m}" for t, m in _re.findall(r"assume_specification<[^\[]*>\[\s*(\w+)::<[^>]*>::(\w+)\s*\]", text)]
    return plain + generic


ATOMIC_TRACE = Path(__file__).with_name("atomic_trace.rs")
IEEE64 = Path(__file__).with_name("ieee64.rs")
IEEE32 = Path(__file__).with_name("ieee32.rs")  # generated from ieee64.rs by gen_ieee32.py
TRUSTED = {"vopt_std_specs.rs": STD_SPECS, "vopt_atomic.rs": ATOMIC_TRACE, "vopt_ieee64.rs": IEEE64, "vopt_ieee32.rs": IEEE32}


# the trusted modules use `unsafe` inside Verus's macros and skip docs; crate-level lint levels
# like `#![deny(unsafe_code, missing_docs)]` must not reject them
MOD_ALLOW = "#[allow(unused, unsafe_code, missing_docs, unreachable_pub, missing_debug_implementations, unused_qualifications, unused_results, elided_lifetimes_in_paths, clippy::all, warnings)]"


def relax_forbid(s: str) -> str:
    """`#![forbid(...)]` cannot be overridden by the trusted modules' `allow`; downgrade it to
    `deny` in the verification copy only. The final patch is spliced item by item into the
    user's pristine files, so their `forbid` stays (and still rejects unsafe candidates)."""
    return re.sub(r"^(\s*)#!\[forbid\(", r"\1#![deny(", s, flags=re.M)


def install_std_specs(lib_rs: Path) -> None:
    """Copy the reviewed std specs, atomic wrappers and IEEE float model into the crate as
    `mod vopt_std_specs` / `mod vopt_atomic` / `mod vopt_ieee64` / `mod vopt_ieee32` (before the erasure snapshot, so
    they are part of the baseline)."""
    shutil.copy2(STD_SPECS, lib_rs.parent / "vopt_std_specs.rs")
    shutil.copy2(ATOMIC_TRACE, lib_rs.parent / "vopt_atomic.rs")
    shutil.copy2(IEEE64, lib_rs.parent / "vopt_ieee64.rs")
    shutil.copy2(IEEE32, lib_rs.parent / "vopt_ieee32.rs")
    s = lib_rs.read_text()
    if "mod vopt_std_specs;" not in s:
        s = s.replace(ROOT_IMPORT, ROOT_IMPORT + MOD_ALLOW + "\nmod vopt_std_specs; // vopt: reviewed std specs (trusted)\n", 1)
    if "mod vopt_atomic;" not in s:
        s = s.replace(ROOT_IMPORT, ROOT_IMPORT + MOD_ALLOW + "\npub(crate) mod vopt_atomic; // vopt: traced atomic wrappers (trusted)\n", 1)
    if "mod vopt_ieee32;" not in s:
        s = s.replace(ROOT_IMPORT, ROOT_IMPORT + MOD_ALLOW + "\npub(crate) mod vopt_ieee32; // vopt: IEEE 754 f32 model (trusted)\n", 1)
    if "mod vopt_ieee64;" not in s:
        s = s.replace(ROOT_IMPORT, ROOT_IMPORT + MOD_ALLOW + "\npub(crate) mod vopt_ieee64; // vopt: IEEE 754 f64 model (trusted)\n", 1)
    lib_rs.write_text(relax_forbid(s))


def create(repo_src: Path, pkg: str, run_dir: Path, vstd_path: Optional[str] = None, allow_requires: bool = False, float_tolerance: bool = False) -> State:
    run_dir.mkdir(parents=True, exist_ok=True)
    repo = run_dir / "repo"
    subprocess.run(
        ["rsync", "-a", "--exclude", "target", "--exclude", ".stacked-target", "--exclude", ".git", "--exclude", "node_modules", f"{repo_src}/", f"{repo}/"],
        check=True,
    )
    meta = json.loads(
        subprocess.run(["cargo", "metadata", "--no-deps", "--format-version", "1"], cwd=repo, capture_output=True, text=True, check=True).stdout
    )
    pk = next((p for p in meta["packages"] if p["name"] == pkg), None)
    if pk is None:
        raise RuntimeError(f"package `{pkg}` not found; packages: {', '.join(p['name'] for p in meta['packages'])}")
    manifest = Path(pk["manifest_path"])
    root_manifest = Path(meta["workspace_root"]) / "Cargo.toml"
    shared = WORK / ".crate-target" / Path(repo_src).name
    tc = toolchain()
    (repo / "rust-toolchain.toml").write_text(f'[toolchain]\nchannel = "{tc.rsplit("-", 4)[0] if tc.count("-") >= 4 else tc}"\n')
    add_vstd(manifest, root_manifest, vstd_path)
    for m in {manifest, root_manifest}:
        if m.exists():  # `[lints] unsafe_code = "forbid"` would reject the trusted modules
            m.write_text(re.sub(r'^(\s*[\w.-]+\s*=\s*(?:\{[^}\n]*level\s*=\s*)?)"forbid"', r'\1"deny"', m.read_text(), flags=re.M))
    lib = next((t for t in pk["targets"] if "lib" in t["kind"] or "rlib" in t["kind"]), None)
    if lib is None:
        raise RuntimeError(f"package `{pkg}` has no library target")
    import_vstd(Path(lib["src_path"]), pk.get("edition", "2021"))
    install_std_specs(Path(lib["src_path"]))
    st = State(
        repo_src=str(repo_src),
        repo=str(repo),
        pkg=pkg,
        pkg_dir=str(manifest.parent.relative_to(repo)),
        manifest=str(manifest),
        plain_target=str(shared / "plain"),
        verus_target=str(shared / "verus"),
        baseline=str(run_dir / "baseline.json"),
        run_dir=str(run_dir),
        vstd_path=vstd_path,
        allow_requires=allow_requires,
        float_tolerance=float_tolerance,
    )
    st.save()
    return st


# ------------------------------------------------------------------ checks (all re-run by the orchestrator)


def snapshot(st: State, on_log=None, stop=None) -> dict:
    return vlab(["crate-snapshot", "--dir", st.repo, "--pkg", st.pkg, "--out", st.baseline], on_log=on_log, stop=stop, target_dir=Path(st.plain_target))


def erasure(st: State, on_log=None, stop=None) -> dict:
    return vlab(
        ["crate-diff", "--dir", st.repo, "--pkg", st.pkg, "--baseline", st.baseline, "--allow-prefix", "vopt_"],
        on_log=on_log,
        stop=stop,
        target_dir=Path(st.plain_target),
    )


def verify(st: State, on_log=None, stop=None, timeout: int = 1800) -> dict:
    return vlab(
        ["crate-verify", "--dir", st.repo, "--pkg", st.pkg, "--timeout", str(timeout)],
        on_log=on_log,
        stop=stop,
        target_dir=Path(st.verus_target),
    )


def spec(st: State, with_candidate: bool) -> dict:
    args = ["crate-spec", "--file", str(st.path(st.file)), "--fn", st.target, "--pkg-dir", str(Path(st.repo) / st.pkg_dir)]
    if with_candidate:
        args += ["--candidate", st.cand_name]
    if st.allow_requires:
        args += ["--allow-requires"]
    return vlab(args)


def guard(code: str, scratch: Path) -> dict:
    p = scratch / "candidate_snippet.rs"
    p.write_text(code)
    return vlab(["crate-guard", "--file", str(p)])


def _cargo_test(st: State, test: str, env_extra: dict, on_log=None, stop=None, timeout_s: float = 1800) -> tuple[int, str, str]:
    env = _cargo_env(st.plain_target, st.repo) | env_extra
    cmd = ["cargo", "test", "--release", "-p", st.pkg, "--lib", "--", f"vopt_harness::{test}", "--nocapture", "--test-threads=1"]
    return run_process(cmd, cwd=Path(st.repo), env=env, on_log=on_log, stop=stop, timeout_s=timeout_s)


def _compile_errors(text: str) -> str:
    blocks, cur = [], []
    for line in text.splitlines():
        if line.startswith("error") or line.startswith("warning: unused"):
            if cur:
                blocks.append("\n".join(cur))
            cur = [line] if line.startswith("error") and not line.startswith("error: could not compile") else []
        elif cur:
            cur.append(line)
    if cur:
        blocks.append("\n".join(cur))
    return "\n\n".join(blocks)[:8000]


def equiv(st: State, cases: int = 20000, on_log=None, stop=None) -> dict:
    try:
        code, out, err = _cargo_test(st, "vopt_equiv", {"VOPT_CASES": str(cases)}, on_log=on_log, stop=stop)
    except TimeoutError:
        return {"ok": False, "kind": "timeout", "detail": "the differential test timed out"}
    allout = out + "\n" + err
    if "VOPT_EQUIV" in allout and code == 0:
        return {"ok": True, "cases": cases}
    m = re.search(r"VOPT_MISMATCH.*?(?=\n\S|\nnote:|\Z)", allout, re.S)
    if m:
        return {"ok": False, "kind": "mismatch", "detail": m.group(0)[:4000]}
    ce = _compile_errors(err)
    if ce:
        return {"ok": False, "kind": "compile", "detail": ce}
    pm = re.search(r"panicked at.*?(?=\n\S|\Z)", allout, re.S)
    return {"ok": False, "kind": "panic" if pm else "error", "detail": (pm.group(0) if pm else allout[-4000:])[:4000]}


def bench(st: State, on_log=None, stop=None) -> dict:
    try:
        code, out, err = _cargo_test(st, "vopt_bench", {}, on_log=on_log, stop=stop)
    except TimeoutError:
        return {"ok": False, "detail": "the benchmark timed out"}
    m = re.search(r"VOPT_BENCH (\{.*\})", out + err)
    if code != 0 or not m:
        return {"ok": False, "detail": (_compile_errors(err) or (out + err)[-3000:])}
    return {"ok": True, **json.loads(m.group(1))}


# ------------------------------------------------------------------ source editing


def append_harness(st: State) -> None:
    p = st.path(st.file)
    s = p.read_text()
    if HARNESS_BEGIN not in s:
        p.write_text(s.rstrip() + "\n" + HARNESS_TEMPLATE)


def candidate_region(st: State) -> Optional[str]:
    s = st.path(st.file).read_text()
    i, j = s.find(CAND_BEGIN), s.find(CAND_END)
    if i < 0 or j < i:
        return None
    return s[i + len(CAND_BEGIN) : j].strip("\n")


def set_candidate(st: State, code: str) -> None:
    p = st.path(st.file)
    s = p.read_text()
    i, j = s.find(CAND_BEGIN), s.find(CAND_END)
    if i < 0 or j < i:
        raise RuntimeError("candidate markers are missing from the target file")
    # keep the indentation of the begin marker
    line_start = s.rfind("\n", 0, i) + 1
    indent = s[line_start:i]
    body = "\n".join((indent + l) if l.strip() else "" for l in code.strip("\n").splitlines())
    p.write_text(s[: i + len(CAND_BEGIN)] + "\n" + body + "\n" + indent + s[j:])


def verus_context(st: State, limit: int = 30000) -> str:
    """The `verus!` blocks of the target file (the lifted target, its specs and helpers)."""
    s = st.path(st.file).read_text()
    out, pos = [], 0
    while True:
        i = s.find("verus! {", pos)
        if i < 0:
            break
        depth, j = 0, s.find("{", i)
        k = j
        while k < len(s):
            if s[k] == "{":
                depth += 1
            elif s[k] == "}":
                depth -= 1
                if depth == 0:
                    break
            k += 1
        out.append(s[i : k + 1])
        pos = k + 1
    text = "\n\n".join(out)
    return text if len(text) <= limit else text[:limit] + "\n…(truncated)"


def harness_region(st: State) -> str:
    s = st.path(st.file).read_text()
    i, j = s.find(HARNESS_BEGIN), s.find(HARNESS_END)
    return s[i + len(HARNESS_BEGIN) : j].strip() if 0 <= i < j else ""


def copy_file_from_src(st: State, rel: str, dst_root: Path) -> Path:
    dst = dst_root / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(Path(st.repo_src) / rel, dst)
    return dst
