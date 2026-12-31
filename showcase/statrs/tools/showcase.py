#!/usr/bin/env python3
"""Build showcase/statrs/: one folder per proved, stacked speedup."""
import json, re, shutil, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]  # repo root
RUNS = ROOT / "work/crate-runs"
STACK = ROOT / "work/targets/statrs-stacked"
OUT = ROOT / "showcase/statrs"

# (slug, commit, run, tdir, title)
ITEMS = [
    ("01-mann-whitney-exact-pvalue", "29c902e", "20261223-174359-region-statrs-0191-statrs-6mgc", "t0", "Mann-Whitney U exact p-value"),
    ("02-checked-multinomial", "c8324fe", "20261230-223738-region-statrs-stacked-statrs-14r5", "t2", "checked_multinomial"),
    ("03-hypergeometric-sf", "0656df1", "20261231-014108-region-statrs-stacked-statrs-6700", "t0", "Hypergeometric::sf"),
    ("04-hypergeometric-cdf", "35073d7", "20261230-002009-region-statrs-stacked-statrs-1ipp", "t2", "Hypergeometric::cdf"),
    ("05-binomial-entropy", "9715f4d", "20261230-223738-region-statrs-stacked-statrs-14r5", "t3", "Binomial::entropy"),
    ("06-ks-onesample-pvalue", "55ca899", "20261229-232002-region-statrs-stacked-statrs-0ydv", "t3", "Kolmogorov-Smirnov one-sample p-value"),
    ("07-digamma", "79a3cc6", "20261231-044133-region-statrs-stacked-statrs-gs72", "t1", "digamma (error bound, not in thread)"),
]


def git(*a):
    return subprocess.run(["git", "-C", str(STACK), *a], capture_output=True, text=True, check=True).stdout


def split_diff(diff):
    """Whole-function diff -> (before, after) text, one block per hunk."""
    before, after = [], []
    for line in diff.splitlines():
        if line.startswith(("diff ", "index ", "--- ", "+++ ")):
            continue
        if line.startswith("@@"):
            before.append("\n// ..."); after.append("\n// ...")
            continue
        tag, body = line[:1], line[1:]
        if tag in (" ", "-"):
            before.append(body)
        if tag in (" ", "+"):
            after.append(body)
    return "\n".join(before).strip() + "\n", "\n".join(after).strip() + "\n"


def target_summary(run, name):
    s = json.loads((RUNS / run / "summary.json").read_text())
    for t in s.get("targets", []):
        if t.get("target") == name and t.get("lifted"):
            return t
    return next(t for t in s["targets"] if t.get("accepted"))


def full_report(T, fallback):
    """The prover's final DONE: message, untruncated, from its trajectory."""
    best = ""
    def walk(x):
        nonlocal best
        if isinstance(x, str):
            i = x.find("DONE:")
            if i >= 0 and len(x) - i >= len(best):
                best = x[i:]
        elif isinstance(x, dict):
            for v in x.values(): walk(v)
        elif isinstance(x, list):
            for v in x: walk(v)
    for f in sorted(T.glob("region-*.traj.json")):
        for line in f.read_text().splitlines():
            try: walk(json.loads(line))
            except Exception: pass
    if not best:
        return fallback
    # the tool's own wrapper text sometimes follows the report
    return best.split("VOPT_END")[0].strip()


def contract_md(fb):
    spec = fb["spec"]
    out = [f"Source: {fb.get('source', '?')}. Frozen before the prover started; the prover could not change it.\n"]
    for c in spec["contracts"]:
        out.append(f"## `{c['fn']}` — variant `{c.get('variant') or 'single'}`\n")
        out.append("```rust")
        for r in c.get("requires", []):
            out.append(f"requires {r}")
        for e in c.get("ensures", []):
            out.append(f"ensures  {e}")
        out.append("```\n")
    if spec.get("helpers"):
        out.append("## Spec helpers (what the contract's names mean)\n")
        out.append("```rust\n" + "\n\n".join(h.strip() for h in spec["helpers"]) + "\n```\n")
    if spec.get("rationale"):
        out.append("## The bound agent's rationale\n")
        out.append(spec["rationale"].strip() + "\n")
    calls = fb.get("calls") if isinstance(fb.get("calls"), dict) else {}
    if calls.get("fieldAccessors"):
        out.append("Private fields were rewritten to accessors: " + ", ".join(calls["fieldAccessors"]) + "\n")
    return "\n".join(out)


def proof_annotations(text):
    """Pull out the lines that carry the proof: specs, invariants, lemmas."""
    keep = re.compile(r"\b(requires|ensures|invariant|decreases|proof fn|spec fn|assert|lemma_|by \(|forall|exists)\b")
    lines = text.splitlines()
    out = []
    for i, l in enumerate(lines):
        if keep.search(l) and not l.lstrip().startswith("///"):
            out.append(f"{i + 1:5}: {l}")
    return "\n".join(out) + "\n"


def main():
    for old in list(OUT.glob("0*")) + [OUT / "trusted"]:
        shutil.rmtree(old, ignore_errors=True)
    (OUT / "trusted").mkdir(parents=True)
    index = []
    for slug, commit, run, tn, title in ITEMS:
        d = OUT / slug
        (d / "proof").mkdir(parents=True)
        T = RUNS / run / tn
        msg = git("show", "-s", "--format=%B", commit)
        file = re.search(r"^file: (.+)$", msg, re.M).group(1)
        name = msg.split(": ")[0]
        diff = git("diff", "--function-context", f"{commit}~1", commit, "--", file)
        (d / "change.diff").write_text(diff)
        b, a = split_diff(diff)
        (d / "before.rs").write_text(f"// statrs 0.19.1, {file} — changed functions, BEFORE\n" + b)
        (d / "after.rs").write_text(f"// {file} — changed functions, AFTER (plain Rust, as merged)\n" + a)
        region = json.loads((T / "region.json").read_text())
        fb = region["frozenBounds"]
        (d / "contract.json").write_text(json.dumps(fb["spec"], indent=2) + "\n")
        (d / "contract.md").write_text(f"# Frozen contract: {title}\n\n" + contract_md(fb))
        lifted = (T / "repo" / file).read_text()
        proved = (T / "cand" / file).read_text()
        (d / "proof/original_lifted.rs").write_text(lifted)
        (d / "proof/optimized_proved.rs").write_text(proved)
        (d / "proof/original_annotations.txt").write_text(proof_annotations(lifted))
        (d / "proof/optimized_annotations.txt").write_text(proof_annotations(proved))
        for f in ["vopt_ieee64.rs", "vopt_std_specs.rs"]:
            src = T / "cand/src" / f
            if src.exists() and not (OUT / "trusted" / f).exists():
                shutil.copy(src, OUT / "trusted" / f)
        t = target_summary(run, name)
        (d / "agent-report.md").write_text(f"# Prover agent's own report: {title}\n\n"
                                          "Written by the agent itself; the checks in README.md are what make it trustworthy.\n\n"
                                          + full_report(T, str(t.get("agent", ""))).strip() + "\n")
        meta = {k: t.get(k) for k in ["target", "speedup", "worst", "origNs", "candNs", "proofScope", "trustedSpecs",
                                      "blackBoxes", "ieeeModel", "floatBounds", "changed", "exposed"]}
        meta.update(commit=commit, run=run, tdir=tn, file=file)
        (d / "meta.json").write_text(json.dumps(meta, indent=2) + "\n")
        index.append((slug, title, meta))
        print(slug, "ok", len(diff.splitlines()), "diff lines")
    (OUT / "index.json").write_text(json.dumps([m for _, _, m in index], indent=2) + "\n")


main()
