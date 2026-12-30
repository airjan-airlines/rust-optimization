"""Command line: `vopt run <corpus-case|file.rs> [flags]`.

Prints a readable line per event; the full event stream goes to runs/<runId>.jsonl, which the
web UI replays.
"""
from __future__ import annotations

import argparse
import json
import os
import signal
import sys
from pathlib import Path
from typing import Optional

from .paths import CORPUS, ROOT, RUNS
from .proposers import make_proposer
from .proposers.openai_proposer import DEFAULT_EFFORT, DEFAULT_MODEL
from .run import DEFAULT_OPTIONS, Run
from .store import create_log, new_run_id
from .vlab import ensure_vlab, kani_versions


def load_dotenv(path: Path) -> None:
    """Minimal .env loader (KEY=VALUE lines); never overrides variables already set."""
    try:
        text = path.read_text()
    except OSError:  # missing, or denied (agents run sandboxed without access to secrets)
        return
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        k = k.strip().removeprefix("export ").strip()
        v = v.strip().strip('"').strip("'")
        os.environ.setdefault(k, v)


def _f2(x: Optional[float]) -> str:
    return "-" if x is None else f"{x:.2f}"


def short(e: dict) -> Optional[str]:
    a = f"#{e['attempt']} " if "attempt" in e else ""
    t = e["t"]
    if t == "run_started":
        return f"run {e['runId']} ({e['versions']['proposer']}, model {e['versions'].get('model')}) opts={json.dumps(e['options'])}"
    if t == "contract_result":
        names = ", ".join(x["name"] for x in e["entries"])
        viol = " ".join(f"[{x['rule']}@{x['line']}]" for x in e["violations"])
        return f"contract {'ok' if e['ok'] else 'FAILED'}: {names} {viol}"
    if t == "setup_result":
        v = e.get("verus")
        if v:
            rounds = f", {v['liftRounds']} round(s)" if v.get("liftRounds") else ""
            return (
                f"setup {'ok' if e['ok'] else 'FAILED'} (verus, lifted reference: {v['lifted']}{rounds}): "
                f"proved {', '.join(v['proved']) or '-'}; tested only {', '.join(v['testedOnly']) or '-'}"
            )
        return f"setup {'ok' if e['ok'] else 'FAILED'}: " + " ".join(f"{d['fn']}={d['verdict']}({d.get('solveMs')}ms)" for d in e["refSanity"])
    if t == "attempt_started":
        return f"\n── attempt {e['attempt']}"
    if t == "llm_proposal":
        p = e["proposal"]
        return f"{a}proposal: \"{p['strategy']}\" ({p['confidence']}), diff {len(e['diff'].splitlines())} lines"
    if t == "stage_result":
        d = e["detail"]
        st = e["stage"]
        if st == "verus":
            ff = f": {','.join(d['failedFns'])}" if d.get("failedFns") else ""
            extra = f" {d['verdict']} ({d.get('verified')} verified, {d.get('errors')} errors{ff}) round {d.get('round', 0)}"
        elif st == "kani":
            extra = f" {d.get('verdict')} {d.get('solveMs')}ms {d.get('solver')}"
        elif st == "bench" and d.get("perFn"):
            r = d["perFn"][0]
            extra = f" best {_f2(r.get('bestNs'))}ns → cand {_f2(r.get('candNs'))}ns ({r.get('gainPct')}%)"
        elif d.get("counterexample"):
            extra = f" cex: {d['counterexample']['input']}"
        elif d.get("error"):
            extra = f" error: {str(d['error'])[:200]}"
        else:
            extra = ""
        fn = f"[{e['fn']}]" if e.get("fn") else ""
        return f"{a}  {'✓' if e['ok'] else '✗'} {st}{fn} {e['ms']}ms{extra}"
    if t == "decision":
        note = f"\n   note: {e['edgeCaseGap']}" if e.get("edgeCaseGap") else ""
        return f"{a}→ {e['action'].upper()}: {e['reason']}{note}"
    if t == "run_finished":
        s = e["summary"]
        lines = [
            f"\n══ finished: {s['outcome']} — {s['reason']}; {s['accepted']}/{s['attempts']} accepted, "
            f"{s['counterexamplesCaught']} counterexamples caught, {s['durationMs'] / 1000:.1f}s"
        ]
        for f in s["perFn"]:
            ev = "TESTED ONLY (no proof)" if f.get("evidence") == "tested_only" else ("" if f.get("evidence") == "unchanged" else f"proof {f['proofMs']}ms")
            unch = " (unchanged)" if f.get("changed") is False else ""
            sp = "-" if f.get("speedup") is None else f"{f['speedup']:.2f}"
            lines.append(f"   {f['fn']:<14} {_f2(f.get('refNs'))}ns → {_f2(f.get('finalNs'))}ns  x{sp}{unch}  {ev}")
        if s.get("llmCalls") is not None:
            lines.append(f"   model calls: {s['llmCalls']}")
        return "\n".join(lines)
    return None


def _add_run_flags(p: argparse.ArgumentParser) -> None:
    D = DEFAULT_OPTIONS
    p.add_argument("--max-attempts", type=int, default=D["maxAttempts"], help="attempt budget [%(default)s]")
    p.add_argument("--plateau", type=int, default=D["plateau"], help="stop after N attempts without an accept, once one was accepted; 0 = off [%(default)s]")
    p.add_argument("--min-gain", type=float, default=D["minGainPct"], help="a changed function must improve by at least this %% [%(default)s]")
    p.add_argument("--max-regress", type=float, default=D["maxRegressPct"], help="no changed function may regress more than this %% [%(default)s]")
    p.add_argument("--kani-timeout", type=int, default=D["kaniTimeoutSec"], help="Kani: per harness, per solver (s) [%(default)s]")
    p.add_argument("--cases", type=int, default=D["proptestCases"], help="property-test cases [%(default)s]")
    p.add_argument("--proposer", default=D["proposer"], choices=["openai", "scripted"])
    p.add_argument("--model", default=None, help=f"OpenAI model id [{DEFAULT_MODEL}]")
    p.add_argument("--effort", default=None, help=f"reasoning effort: low|medium|high|xhigh|max [{DEFAULT_EFFORT}]")
    p.add_argument("--temperature", type=float, default=None, help="only used with --effort none")
    p.add_argument("--style", default=D["style"], choices=["default", "bold"])
    p.add_argument("--prover", default=D["prover"], choices=["verus", "kani"])
    p.add_argument("--proof-repairs", type=int, default=D["proofRepairs"], help="Verus: LLM rounds to fix a failing proof per attempt [%(default)s]")
    p.add_argument("--lift-attempts", type=int, default=D["liftAttempts"], help="Verus: LLM rounds to lift the reference [%(default)s]")
    p.add_argument("--verus-rlimit", type=float, default=D["verusRlimit"], help="Verus: Z3 resource limit per function [%(default)s]")
    p.add_argument("--verus-timeout", type=int, default=D["verusTimeoutSec"], help="Verus: wall-clock limit per verification (s) [%(default)s]")
    p.add_argument("--quiet", action="store_true")


def options_from(a: argparse.Namespace) -> dict:
    return {
        **DEFAULT_OPTIONS,
        "maxAttempts": a.max_attempts,
        "plateau": a.plateau,
        "minGainPct": a.min_gain,
        "maxRegressPct": a.max_regress,
        "kaniTimeoutSec": a.kani_timeout,
        "proptestCases": a.cases,
        "proposer": a.proposer,
        "model": a.model or os.environ.get("OPENAI_MODEL") or DEFAULT_MODEL,
        "reasoningEffort": a.effort or os.environ.get("OPENAI_EFFORT") or DEFAULT_EFFORT,
        **({"temperature": a.temperature} if a.temperature is not None else {}),
        "style": a.style,
        "prover": a.prover,
        "proofRepairs": a.proof_repairs,
        "liftAttempts": a.lift_attempts,
        "verusRlimit": a.verus_rlimit,
        "verusTimeoutSec": a.verus_timeout,
    }


def cmd_run(a: argparse.Namespace) -> int:
    ensure_vlab(lambda s: print(s, file=sys.stderr))
    target = a.target
    corpus_id: Optional[str] = None
    if (CORPUS / target / "reference.rs").exists():
        corpus_id = target
        source = (CORPUS / target / "reference.rs").read_text()
    else:
        source = Path(target).read_text()
    opts = options_from(a)
    proposer = make_proposer(opts, corpus_id)
    versions = {**kani_versions(), "model": proposer.model, "proposer": proposer.name}
    run_id = new_run_id(corpus_id or "paste")
    log = create_log(run_id)
    counts: dict = {}

    def on_event(e: dict) -> None:
        log.push(e)
        counts[e["t"]] = counts.get(e["t"], 0) + 1
        if not a.quiet:
            s = short(e)
            if s:
                print(s, flush=True)

    run = Run(run_id, source, opts, proposer, versions, on_event, corpus_id)
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: run.stop("interrupted"))
    summary = run.start()
    print(f"\nevents: {json.dumps(counts)}\nlog: runs/{run_id}.jsonl")
    return 1 if summary["outcome"] == "error" else 0


def cmd_check_events(a: argparse.Namespace) -> int:
    from .events import check_event

    bad = 0
    for f in a.files:
        for i, line in enumerate(Path(f).read_text().splitlines(), 1):
            if not line.strip():
                continue
            for prob in check_event(json.loads(line)):
                bad += 1
                print(f"{f}:{i}: {prob}")
    print("ok" if not bad else f"{bad} problem(s)")
    return 1 if bad else 0


def cmd_crate(a: argparse.Namespace) -> int:
    from .crate.pipeline import CrateRun
    from .store import RunLog

    ensure_vlab(lambda s: print(s, file=sys.stderr))
    repo = Path(a.repo).resolve()
    opts = {
        "model": a.model,
        "reasoningEffort": a.effort,
        "proposer": "openai",
        "survey": a.survey,
        "maxTargets": a.max_targets,
        "attempts": a.attempts,
        "proofRepairs": a.proof_repairs,
        "fixRounds": a.fix_rounds,
        "minGainPct": a.min_gain,
        "plateau": a.plateau,
        "liftSteps": a.lift_steps,
        "surveySteps": a.survey_steps,
        "vstdPath": a.vstd_path,
        "skipCrateTests": a.skip_crate_tests,
        "surveyHint": a.survey_hint or "",
        "allowRequires": a.allow_requires,
    }
    proposer = make_proposer(opts)
    run_id = new_run_id(f"crate-{repo.name}-{a.pkg}")
    (RUNS / "crate").mkdir(parents=True, exist_ok=True)
    log = RunLog(run_id, RUNS / "crate" / f"{run_id}.jsonl")
    if not a.quiet:
        log.subscribe(lambda e: (lambda s: s and print(s, flush=True))(crate_short(e)))
    run = CrateRun(repo, a.pkg, opts, log, proposer)
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: run.stop.set())
    targets = None
    if a.target:
        targets = []
        for t in a.target:
            f, _, fn = t.partition(":")
            targets.append({"file": f, "fn": fn})
    summary = run.run(targets)
    slim = {**summary, "targets": [{k: v for k, v in t.items() if k != "patch"} for t in summary.get("targets", [])]}
    print("\n" + json.dumps(slim, indent=2)[:6000])
    print(f"log: runs/crate/{run_id}.jsonl\nwork: {run.run_dir}")
    return 0 if summary.get("status") != "error" else 1


def crate_short(e: dict) -> str:
    t = e.get("t")
    if t == "stage_result":
        r = e.get("result") or {}
        extra = ""
        if e["stage"] in ("bench", "bench[identity]") and r.get("ok"):
            extra = f" orig {r.get('orig_ns'):.2f} ns, cand {r.get('cand_ns'):.2f} ns"
        elif e["stage"] in ("verus", "verus-baseline"):
            extra = f" {r.get('verdict')} ({r.get('verified')} verified, {r.get('errors')} errors)"
        elif not r.get("ok"):
            extra = " " + str(r.get("detail") or r.get("error") or "")[:300].replace("\n", " | ")
        a = f"#{e['attempt']} " if e.get("attempt") else ""
        return f"  {a}{'✓' if e['ok'] else '✗'} {e['stage']} {e['ms']}ms{extra}"
    if t == "agent_step":
        if e.get("kind") == "action":
            return f"  [{e.get('role')} {e.get('step')}] $ {e.get('command', '')[:160].splitlines()[0] if e.get('command') else ''}"
        return ""
    if t == "agent_finished":
        return f"  [{e.get('role')}] finished: {e.get('exitStatus')} after {e.get('steps')} steps, {e.get('seconds')} s {('— ' + e['submission'][:200]) if e.get('submission') else ''}"
    if t == "survey_result":
        return "survey:\n" + "\n".join(f"  - {x.get('file')}:{x.get('fn')} — {str(x.get('idea', ''))[:120]}" for x in e.get("targets", []))
    if t == "target_started":
        return f"\n══ target {e.get('file')}:{e.get('target')}"
    if t == "lift_result":
        return f"  lift: {'OK' if e.get('ok') else 'FAILED'}"
    if t == "baseline":
        return f"  baseline: original {e['origNs']:.2f} ns, identity {e['identityNs']:.2f} ns (noise {e['noisePct']}%)"
    if t == "llm_proposal":
        return f"#{e.get('attempt')} proposal{' (fix)' if e.get('fix') else ''}{' (repair %d)' % e['repairRound'] if e.get('repairRound') else ''}: {e.get('strategy', '')[:200]}"
    if t == "decision":
        return f"#{e.get('attempt')} → {e.get('reason', '')[:300]}"
    if t == "target_finished":
        scope = " (under its requires; callers not checked)" if e.get("proofScope") == "conditional" else ""
        if e.get("trustedSpecs"):
            scope += f" (trusts reviewed std specs: {', '.join(e['trustedSpecs'])})"
        return f"══ {e.get('target')}: " + (f"x{e.get('speedup')} proved{scope}" if e.get("accepted") else f"no accepted candidate ({e.get('reason') or 'see history'})")
    if t in ("run_error",):
        return f"ERROR {e.get('error')}"
    return ""


def cmd_region(a: argparse.Namespace) -> int:
    from .crate.region import make_run
    from .store import RunLog

    ensure_vlab(lambda s: print(s, file=sys.stderr))
    repo = Path(a.repo).resolve()
    opts = {
        "model": a.model,
        "reasoningEffort": a.effort,
        "proposer": "openai",
        "survey": a.survey,
        "maxTargets": a.max_targets,
        "minGainPct": a.min_gain,
        "surveySteps": a.survey_steps,
        "regionSteps": a.steps,
        "vstdPath": a.vstd_path,
        "skipCrateTests": a.skip_crate_tests,
        "skipCrateBenches": a.skip_crate_benches,
        "surveyHint": a.survey_hint or "",
        "allowRequires": a.allow_requires,
        "stressRuns": a.stress_runs,
        "floatTolerance": a.float_tolerance or getattr(a, "float_mode", "exact") in ("bound", "both"),
        "floatMode": getattr(a, "float_mode", "both"),
        "boundAgent": a.bound_agent,
        "boundModel": a.bound_model,
        "boundFile": a.float_bound_file,
        "regionMode": True,
    }
    run_id = new_run_id(f"region-{repo.name}-{a.pkg}")
    (RUNS / "crate").mkdir(parents=True, exist_ok=True)
    log = RunLog(run_id, RUNS / "crate" / f"{run_id}.jsonl")
    if not a.quiet:
        log.subscribe(lambda e: (lambda s: s and print(s, flush=True))(region_short(e)))
    run = make_run()(repo, a.pkg, opts, log, None)
    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, lambda *_: run.stop.set())
    targets = None
    if a.target or a.resume_draft:
        targets = []
        for t in a.target or []:
            f, _, fn = t.partition(":")
            targets.append({"file": f, "fn": fn, "idea": a.idea or ""})
        for d in a.resume_draft or []:
            sd = json.loads((Path(d) / "state.json").read_text())
            targets.append({"file": sd["file"], "fn": sd["target"], "idea": "", "draft": str(Path(d).resolve())})
    summary = run.run(targets)
    slim = {**summary, "targets": [{k: v for k, v in t.items() if k != "patch"} for t in summary.get("targets", [])]}
    print("\n" + json.dumps(slim, indent=2)[:8000])
    print(f"log: runs/crate/{run_id}.jsonl\nwork: {run.run_dir}")
    return 0 if summary.get("status") != "error" else 1


def region_short(e: dict) -> str:
    t = e.get("t")
    if t == "stage_result" and e.get("stage") in ("lift-check", "opt-check", "crate-benches", "finalize"):
        r = e.get("result") or {}
        from .crate.region import format_stages

        body = format_stages(r.get("stages", []), e["stage"]) if r.get("stages") else str(r.get("detail") or "")[:600]
        return f"  {'✓' if e['ok'] else '✗'} {e['stage']} {e['ms']}ms\n" + "\n".join("      " + l for l in body.splitlines()[:40])
    if t == "bounds_frozen":
        if not e.get("contracts"):
            return f"  bound: {e.get('source')}: no float contract needed ({e.get('rationale', '')[:200]})"
        cl = "; ".join(f"{c['fn']}: requires [{', '.join(c['requires'])}] ensures [{', '.join(c['ensures'])}]" for c in e["contracts"])
        return f"  bound FROZEN by {e.get('source')}: {cl}\n      why: {e.get('rationale', '')[:500]}"
    if t == "target_finished":
        bits = []
        if e.get("proofScope") == "conditional":
            bits.append("under its requires; callers not checked")
        if e.get("trustedSpecs"):
            bits.append("trusts reviewed std specs: " + ", ".join(e["trustedSpecs"]))
        if e.get("blackBoxes"):
            bits.append("black boxes: " + ", ".join(e["blackBoxes"]))
        if e.get("ieeeModel"):
            models = e["ieeeModel"] if isinstance(e["ieeeModel"], list) else ["f64"]
            bits.append("trusts the IEEE 754 model (" + ", ".join(f"{m}: vopt_ieee{m[1:]}.rs" for m in models) + ")")
        for fb in e.get("floatBounds") or []:
            import re as _re

            b = _re.sub(r"(\w) \(", r"\1(", fb["bound"]).replace("( ", "(").replace(" )", ")").replace(" ,", ",")
            bits.append(f"{fb['fn']}: result may differ from the original; proved |{fb['output']} - exact| bound: {b}")
        if e.get("frozenBounds"):
            fz = e["frozenBounds"]
            bits.append(f"contract fixed in advance by {fz['source']}, not by the prover")
        if e.get("atomicTrace"):
            st_ = e.get("stress") or {}
            bits.append("same atomic trace" + (f"; stress {st_.get('runs', 0) - st_.get('failed', 0)}/{st_.get('runs', 0)} passed" if st_ else ""))
        scope = f" ({'; '.join(bits)})" if bits else ""
        if e.get("accepted"):
            return f"══ {e.get('target')}: x{e.get('speedup')} ({e.get('measure')}) proved{scope}; changed {len(e.get('changed') or [])} fns, proved at {', '.join(e.get('exposed') or [])}"
        return f"══ {e.get('target')}: not accepted ({e.get('reason')})"
    return crate_short(e)


def cmd_region_check(a: argparse.Namespace) -> int:
    from .crate.region import draft_stages, format_stages, lift_stages, opt_stages
    from .crate.ws import State

    st = State.load(Path(a.run_dir))
    if a.phase == "lift":
        res = lift_stages(st, quick=not a.full)
    elif a.phase == "draft":
        res = draft_stages(st, quick=not a.full, bench=not a.no_bench)
    else:
        res = opt_stages(st, quick=not a.full, bench=not a.no_bench)
    print(format_stages(res, a.phase))
    return 0 if res and all(r["ok"] for r in res) else 1


def cmd_region_finalize(a: argparse.Namespace) -> int:
    """Re-check a proved target (lift, then opt with Verus, outputs, benchmark) and build its
    plain-Rust patch; mark it accepted in the run's summary.json only if everything passes.
    For targets that were proved but failed on a tool bug fixed since (no agent is run)."""
    import json as _json

    from .crate.region import finalize, format_stages, lift_stages, opt_stages
    from .crate.ws import State

    tdir = Path(a.tdir).resolve()
    st = State.load(tdir)
    lift = lift_stages(st, quick=False)
    print(format_stages(lift, "lift"))
    if not (lift and all(r["ok"] for r in lift)):
        return 1
    opt = opt_stages(st, quick=False, bench=True, bench_runs=5)
    print(format_stages(opt, "opt"))
    if not (opt and all(r["ok"] for r in opt)):
        return 1
    b = next(x for x in opt if x["stage"] == "bench")
    need = 1 + a.min_gain / 100
    if b["speedup"] < need or b["worst"] < 1.0:
        print(f"not faster enough: median x{b['speedup']:.3f}, worst x{b['worst']:.3f}")
        return 1
    fin = finalize(st, tdir)
    tests = fin.get("crateTests") or {}
    print("finalize:", {k: v for k, v in fin.items() if k != "patch"})
    ok = bool(fin.get("ok")) and (tests.get("ran") is False or tests.get("ok", False))
    if not ok:
        return 1
    sp = tdir.parent / "summary.json"
    summ = _json.loads(sp.read_text())
    for t in summ.get("targets", []):
        if t.get("target") == st.target:
            t.update({"accepted": True, "speedup": round(b["speedup"], 3), "worst": round(b["worst"], 3),
                      "origNs": b["origNs"], "candNs": b["candNs"], "patch": fin.get("patch"),
                      "final": {k: v for k, v in fin.items() if k != "patch"}, "reason": "",
                      "refinalized": "re-checked and finalized by `vopt region-finalize` after a tool fix"})
    sp.write_text(_json.dumps(summ, indent=1))
    print(f"ACCEPTED {st.target}: x{b['speedup']:.3f} (worst x{b['worst']:.3f})")
    return 0


def cmd_region_bound(a: argparse.Namespace) -> int:
    """Ask the bound agent for contracts of observable changed functions it has not seen yet."""
    import json as _json

    from .crate.region import bound_scope, info
    from .crate.ws import State

    st = State.load(Path(a.run_dir))
    d = info(st)
    if d.get("boundOrder") != "optimize-first":
        print("this run does not use the bound agent (optimize-first)")
        return 1
    r = bound_scope(st, d.get("boundModel") or DEFAULT_MODEL)
    print(r.get("detail", ""))
    for c in r.get("contracts", []):
        print(_json.dumps(c, indent=1))
    from .crate.bounds import describe

    print("\nAll frozen contracts now:\n" + describe((info(st).get("frozenBounds") or {}).get("spec", {"contracts": []})))
    return 0 if r.get("ok") else 1


def cmd_bound_check(a: argparse.Namespace) -> int:
    """(used by the bound agent) check a contract spec before submitting it."""
    from .crate.bounds import check_file
    from .crate.ws import State

    problems = check_file(State.load(Path(a.run_dir)), Path(a.spec))
    print("OK: valid JSON, every output is pinned" if not problems else "REJECTED:\n- " + "\n- ".join(problems))
    return 0 if not problems else 1


def _subst(items: list[str]) -> dict[str, str]:
    out = {}
    for kv in items or []:
        k, _, v = kv.partition("=")
        if not v:
            raise SystemExit(f"--subst {kv}: expected NAME=TYPE")
        out[k.strip()] = v.strip()
    return out


def cmd_extract(a: argparse.Namespace) -> int:
    from .crate.extract import extract_crate

    r = extract_crate(Path(a.src), a.fn, _subst(a.subst), Path(a.out), a.name)
    if r.get("ok"):
        print(f"extracted {', '.join(f['path'] for f in r['fns'])} -> {r['dir']} (builds: {r['build']})")
        for w in r.get("rewrites", []):
            print(f"  rewrite  {w}")
        print(f"  trusted: {r['trusted']}")
        return 0
    print("extraction failed:\n  " + "\n  ".join(r.get("problems") or []))
    if r.get("buildLog"):
        print(r["buildLog"])
    return 1


def cmd_extract_check(a: argparse.Namespace) -> int:
    from .crate.extract import check_back

    r = check_back(Path(a.dir), Path(a.patched), Path(a.proved) if a.proved else None)
    print(("OK  " if r["ok"] else "FAIL ") + r["detail"])
    return 0 if r["ok"] else 1


def cmd_crate_check(a: argparse.Namespace) -> int:
    from .crate.pipeline import check, format_check
    from .crate.ws import State

    st = State.load(Path(a.run_dir))
    res = check(st, only=a.only, quick=not a.full)
    print(format_check(res))
    return 0 if all(r["ok"] for r in res) else 1


def main(argv: Optional[list[str]] = None) -> int:
    load_dotenv(ROOT / ".env")
    ap = argparse.ArgumentParser(prog="vopt", description="Optimize Rust with an LLM; prove every change with Verus.")
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="optimize a pasted module (corpus case name or .rs file)")
    r.add_argument("target")
    _add_run_flags(r)
    r.set_defaults(func=cmd_run)
    c = sub.add_parser("check-events", help="check run logs against the UI event contract")
    c.add_argument("files", nargs="+")
    c.set_defaults(func=cmd_check_events)
    k = sub.add_parser("crate", help="optimize functions inside a real crate (Verus-proved)")
    k.add_argument("repo", help="repository root (workspace) directory")
    k.add_argument("--pkg", required=True, help="cargo package name")
    k.add_argument("--target", action="append", help="FILE:FN (file relative to repo; FN is name or Type::method); repeatable. Default: survey")
    k.add_argument("--survey", type=int, default=5, help="survey: how many candidate functions to list")
    k.add_argument("--survey-hint", default="", help="extra guidance for the survey agent")
    k.add_argument("--max-targets", type=int, default=3)
    k.add_argument("--attempts", type=int, default=4)
    k.add_argument("--proof-repairs", type=int, default=3)
    k.add_argument("--fix-rounds", type=int, default=2)
    k.add_argument("--min-gain", type=float, default=5)
    k.add_argument("--plateau", type=int, default=0)
    k.add_argument("--lift-steps", type=int, default=60)
    k.add_argument("--survey-steps", type=int, default=40)
    k.add_argument("--vstd-path", default=None, help="use a patched vstd (path)")
    k.add_argument("--skip-crate-tests", action="store_true")
    k.add_argument("--allow-requires", action="store_true", help="allow a precondition on the target (reported as a conditional proof; callers are not checked)")
    k.add_argument("--model", default=os.environ.get("OPENAI_MODEL", DEFAULT_MODEL))
    k.add_argument("--effort", default="high")
    k.add_argument("--quiet", action="store_true")
    k.set_defaults(func=cmd_crate)
    rg = sub.add_parser("region", help="optimize across functions inside a real crate (proved at the boundary)")
    rg.add_argument("repo")
    rg.add_argument("--pkg", required=True)
    rg.add_argument("--target", action="append", help="FILE:FN starting point (repeatable); default: survey")
    rg.add_argument("--idea", help="optional hint for the agent")
    rg.add_argument("--resume-draft", action="append", help="an earlier run's target dir (tN): reuse its optimizer draft instead of calling the optimizer; needs --bound-agent")
    rg.add_argument("--survey", type=int, default=3)
    rg.add_argument("--survey-hint")
    rg.add_argument("--max-targets", type=int, default=1)
    rg.add_argument("--min-gain", type=float, default=5.0)
    rg.add_argument("--steps", type=int, default=150)
    rg.add_argument("--survey-steps", type=int, default=40)
    rg.add_argument("--vstd-path")
    rg.add_argument("--skip-crate-tests", action="store_true")
    rg.add_argument("--skip-crate-benches", action="store_true")
    rg.add_argument("--allow-requires", action="store_true")
    rg.add_argument("--stress-runs", type=int, default=50, help="extra crate-test runs when the change touches atomic code")
    rg.add_argument("--float-mode", choices=["exact", "bound", "both"], default="both",
                    help="float contracts the bound agent writes: bit-exact, an error bound, or both (the prover proves either; the result says which)")
    rg.add_argument("--float-tolerance", action="store_true", help="accept float error-bound contracts (results may differ from the original within a proved bound; each bound is listed in the result)")
    rg.add_argument("--bound-agent", action="store_true", help="optimize first, then an independent agent (shown only the original code) fixes the float contracts of exactly the changed observable functions; they are frozen and both versions are proved against them")
    rg.add_argument("--bound-model", help="model for the bound agent (default: --model)")
    rg.add_argument("--float-bound-file", help="JSON file with the frozen float contract (a human chooses the bound instead of the bound agent)")
    rg.add_argument("--model", default=DEFAULT_MODEL)
    rg.add_argument("--effort", default="high")
    rg.add_argument("--quiet", action="store_true")
    rg.set_defaults(func=cmd_region)
    rc = sub.add_parser("region-check", help="(used by the region agent) run the region-mode checks")
    rc.add_argument("run_dir")
    rc.add_argument("--phase", choices=["lift", "opt", "draft"], required=True)
    rc.add_argument("--full", action="store_true")
    rc.add_argument("--no-bench", action="store_true")
    rc.set_defaults(func=cmd_region_check)
    rf = sub.add_parser("region-finalize", help="re-check a proved target and build its patch (after a tool fix); no agent")
    rf.add_argument("tdir")
    rf.add_argument("--min-gain", type=float, default=5.0)
    rf.set_defaults(func=cmd_region_finalize)
    rb = sub.add_parser("region-bound", help="(used by the region agent) ask the bound agent to freeze contracts for newly changed observable functions")
    rb.add_argument("run_dir")
    rb.set_defaults(func=cmd_region_bound)
    bc = sub.add_parser("bound-check", help="(used by the bound agent) check a contract spec: valid JSON, every output pinned")
    bc.add_argument("run_dir")
    bc.add_argument("spec", help="JSON file with the proposed contracts")
    bc.set_defaults(func=cmd_bound_check)
    ex = sub.add_parser("extract", help="copy a (generic, nested) function out of a real crate into a standalone crate")
    ex.add_argument("src", help="source file of the real crate")
    ex.add_argument("fn", help="function name, or a suffix of its enclosing names (inner::rms_row)")
    ex.add_argument("--subst", action="append", default=[], help="type parameter to fill in, e.g. T=f32 (repeatable)")
    ex.add_argument("--out", required=True, help="directory for the standalone crate")
    ex.add_argument("--name", default=None, help="package name (default extract_<fn>)")
    ex.set_defaults(func=cmd_extract)
    xc = sub.add_parser("extract-check", help="check that a patched real function is exactly the proved extracted code")
    xc.add_argument("dir", help="the extracted crate (with extract.json)")
    xc.add_argument("patched", help="the real crate's source file with the change applied")
    xc.add_argument("--proved", default=None, help="the proved code (default DIR/src/lib.rs)")
    xc.set_defaults(func=cmd_extract_check)
    cc = sub.add_parser("crate-check", help="(used by the lift agent) run the crate-mode checks")
    cc.add_argument("run_dir")
    cc.add_argument("--only", choices=["spec", "erasure", "verus", "equiv"])
    cc.add_argument("--full", action="store_true", help="20,000 differential cases instead of 2,000")
    cc.set_defaults(func=cmd_crate_check)
    a = ap.parse_args(argv)
    return a.func(a)


if __name__ == "__main__":
    sys.exit(main())
