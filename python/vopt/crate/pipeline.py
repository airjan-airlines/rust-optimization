"""Crate mode pipeline: survey -> lift (agent) -> candidates (LLM) -> splice -> crate tests.

Everything the agent or the model claims is re-checked here: spec shape, erasure (rustc's
expansion of the whole package with ghost code erased equals the original, except new `vopt_*`
items), Verus, the differential test and the benchmark.
"""
from __future__ import annotations

import json
import re
import shutil
import subprocess
import threading
import time
from pathlib import Path
from typing import Callable, Optional

from ..paths import ROOT, RUNS
from ..store import RunLog
from . import prompts as P
from . import ws
from .agent import run_agent

CHECK_STAGES = ("spec", "erasure", "verus", "equiv")


# ------------------------------------------------------------------ the check (also used by the agent)


def check(st: ws.State, only: Optional[str] = None, quick: bool = False, on_log=None, stop=None) -> list[dict]:
    """Run the check stages in order; stop at the first failure. Returns one dict per stage run."""
    has_cand = ws.candidate_region(st) is not None
    has_harness = bool(ws.harness_region(st)) and "fn vopt_gen" in ws.harness_region(st)
    out: list[dict] = []
    stages = [only] if only else list(CHECK_STAGES)
    for s in stages:
        t0 = time.time()
        if s == "spec":
            r = ws.spec(st, with_candidate=has_cand)
            res = {"stage": "spec", "ok": r["ok"], "detail": "\n".join(r.get("problems", [])), "target": r.get("target")}
            if r["ok"] and not has_cand:
                res["note"] = "candidate markers not found yet (step 2 of the task)"
        elif s == "erasure":
            r = ws.erasure(st, on_log=on_log, stop=stop)
            if r.get("error"):
                res = {"stage": "erasure", "ok": False, "detail": r["error"][-6000:]}
            else:
                res = {"stage": "erasure", "ok": r["ok"], "detail": "\n".join(d["msg"] for d in r.get("diffs", [])[:8]), "added": r.get("added", [])}
        elif s == "verus":
            r = ws.verify(st, on_log=on_log, stop=stop)
            msgs = "\n\n".join(m["text"] for m in r.get("messages", [])[:6])
            res = {
                "stage": "verus",
                "ok": r["verdict"] == "proved",
                "verdict": r["verdict"],
                "verified": r.get("verified"),
                "errors": r.get("errors"),
                "cached": r.get("cached"),
                "detail": msgs or (r.get("raw", "")[-4000:] if r["verdict"] != "proved" else ""),
            }
        elif s == "equiv":
            if not has_harness:
                res = {"stage": "equiv", "ok": False, "detail": "harness not written yet (step 3 of the task)"}
            elif not has_cand:
                res = {"stage": "equiv", "ok": False, "detail": "candidate markers not found (step 2 of the task)"}
            else:
                r = ws.equiv(st, cases=2000 if quick else 20000, on_log=on_log, stop=stop)
                res = {"stage": "equiv", "ok": r["ok"], "detail": r.get("detail", ""), "kind": r.get("kind")}
        else:
            raise ValueError(f"unknown stage {s}")
        res["ms"] = int((time.time() - t0) * 1000)
        out.append(res)
        if not res["ok"]:
            break
    return out


def format_check(results: list[dict]) -> str:
    lines = []
    for r in results:
        extra = (f" ({r['verdict']}, " + ("cached: sources unchanged since the last successful run" if r.get("cached") else f"{r.get('verified')} verified, {r.get('errors')} errors") + ")") if r["stage"] == "verus" else ""
        lines.append(f"{r['stage']:8} {'OK' if r['ok'] else 'FAIL'}{extra}  [{r['ms']} ms]" + (f"  note: {r['note']}" if r.get("note") else ""))
    bad = next((r for r in results if not r["ok"]), None)
    if bad and bad.get("detail"):
        lines += ["", f"--- {bad['stage']} details ---", bad["detail"][:6000]]
    if not bad and len(results) == len(CHECK_STAGES):
        lines += ["", "ALL STAGES OK"]
    return "\n".join(lines)


# ------------------------------------------------------------------ the run


class CrateRun:
    def __init__(self, repo_src: Path, pkg: str, opts: dict, log: RunLog, proposer, stop: Optional[threading.Event] = None):
        self.repo_src = Path(repo_src).resolve()
        self.pkg = pkg
        self.opts = opts
        self.log = log
        self.proposer = proposer
        self.stop = stop or threading.Event()
        self.run_dir = ws.WORK / "crate-runs" / log.id
        self.st: Optional[ws.State] = None
        self.results: list[dict] = []

    # ---- events

    def emit(self, type_: str, **kw) -> None:
        e = {"t": type_, "ts": int(time.time() * 1000)}
        e.update({k: v for k, v in kw.items() if v is not None})
        self.log.push(e)

    def stage(self, name: str, fn: Callable[[], dict], **meta) -> dict:
        self.emit("stage_started", stage=name, **meta)
        t0 = time.time()
        try:
            r = fn()
        except Exception as e:  # noqa: BLE001
            r = {"ok": False, "detail": f"{type(e).__name__}: {e}"}
        self.emit("stage_result", stage=name, ok=bool(r.get("ok")), ms=int((time.time() - t0) * 1000), result=_slim(r), **meta)
        return r

    def on_log(self, stage: str):
        return lambda line: self.emit("stage_log", stage=stage, line=line[:500])

    # ---- phases

    def setup(self) -> bool:
        self.emit("crate_run_started", repo=str(self.repo_src), pkg=self.pkg, opts=self.opts, runDir=str(self.run_dir))
        r = self.stage("setup", lambda: {"ok": True, "state": ws.create(self.repo_src, self.pkg, self.run_dir, self.opts.get("vstdPath"), bool(self.opts.get("allowRequires")), bool(self.opts.get("floatTolerance"))).__dict__})
        if not r["ok"]:
            return False
        self.st = ws.State.load(self.run_dir)
        snap = self.stage("snapshot", lambda: ws.snapshot(self.st, on_log=self.on_log("snapshot"), stop=self.stop))
        if not snap.get("ok"):
            return False
        base = self.stage("verus-baseline", lambda: _verdict(ws.verify(self.st, on_log=self.on_log("verus-baseline"), stop=self.stop)))
        return bool(base.get("ok"))

    def survey(self) -> list[dict]:
        n = self.opts.get("survey", 5)
        traj = self.run_dir / "survey.traj.json"
        self.emit("agent_started", role="survey", task=P.survey_task(self.st, n, region=self.opts.get("regionMode", False))[:4000])
        r = run_agent(
            P.survey_task(self.st, n, self.opts.get("surveyHint", ""), region=self.opts.get("regionMode", False)),
            Path(self.st.repo),
            model=self.opts["model"],
            effort=self.opts.get("surveyEffort", "medium"),
            step_limit=self.opts.get("surveySteps", 40),
            wall_s=1800,
            on_step=lambda e: self.emit("agent_step", role="survey", **e),
            stop=self.stop,
            trajectory=traj,
        )
        _check_agent(r)
        targets = [t for t in P.parse_json_array(r["submission"]) if isinstance(t, dict) and t.get("file") and t.get("fn")]
        self.emit("agent_finished", role="survey", exitStatus=r["exit_status"], steps=r["steps"], seconds=r["seconds"], error=r.get("error"))
        self.emit("survey_result", targets=targets)
        return targets

    def lift(self) -> dict:
        st = self.st
        ws.append_harness(st)
        check_cmd = f"{ROOT}/python/.venv/bin/vopt crate-check {st.run_dir}"
        self.emit("agent_started", role="lift", target=st.target, file=st.file)
        r = run_agent(
            P.lift_task(st, check_cmd),
            Path(st.repo),
            model=self.opts["model"],
            effort=self.opts.get("liftEffort", "high"),
            step_limit=self.opts.get("liftSteps", 60),
            wall_s=self.opts.get("liftWallS", 3600),
            on_step=lambda e: self.emit("agent_step", role="lift", target=st.target, **e),
            stop=self.stop,
            trajectory=self.run_dir / f"lift-{_slug(st.target)}.traj.json",
        )
        self.emit("agent_finished", role="lift", target=st.target, exitStatus=r["exit_status"], steps=r["steps"], seconds=r["seconds"], submission=r["submission"][:2000], error=r.get("error"))
        _check_agent(r)
        if r["submission"].startswith("UNSUITABLE"):
            return {"ok": False, "unsuitable": r["submission"][:1000]}
        # never trust the agent: run the full check ourselves
        res = check(st, on_log=self.on_log("lift-check"), stop=self.stop)
        ok = len(res) == len(CHECK_STAGES) and all(x["ok"] for x in res)
        self.emit("lift_result", target=st.target, ok=ok, stages=[_slim(x) for x in res])
        return {"ok": ok, "stages": res, "agent": r}

    def optimize(self) -> dict:
        st = self.st
        identity = ws.candidate_region(st) or ""
        self._orig_exec_lines = _exec_lines(identity)
        base_bench = self.stage("bench[identity]", lambda: ws.bench(st, on_log=self.on_log("bench"), stop=self.stop), target=st.target)
        if not base_bench.get("ok"):
            return {"ok": False, "reason": "the harness benchmark does not run", "detail": base_bench.get("detail")}
        noise = abs(base_bench["cand_ns"] / base_bench["orig_ns"] - 1) * 100
        self.emit("baseline", target=st.target, origNs=base_bench["orig_ns"], identityNs=base_bench["cand_ns"], noisePct=round(noise, 2))
        best = {"code": identity, "ns": base_bench["orig_ns"], "attempt": 0, "speedup": 1.0, "bench": base_bench}
        orig_ns = base_bench["orig_ns"]
        history: list[dict] = []
        min_gain = self.opts.get("minGainPct", 5)
        accepted = 0
        for attempt in range(1, self.opts.get("attempts", 4) + 1):
            if self.stop.is_set():
                break
            self.emit("attempt_started", target=st.target, attempt=attempt)
            outcome = self._attempt(attempt, best, history, orig_ns, min_gain)
            history.append(outcome["hist"])
            self.emit("decision", target=st.target, attempt=attempt, decision=outcome["decision"], reason=outcome["hist"]["outcome"])
            if outcome["decision"] == "ACCEPT":
                best = outcome["best"]
                accepted += 1
            else:
                ws.set_candidate(st, best["code"])
            if self.opts.get("plateau") and attempt - best["attempt"] >= self.opts["plateau"] and accepted:
                break
        ws.set_candidate(st, best["code"])
        return {"ok": accepted > 0, "best": best, "origNs": orig_ns, "history": history}

    def _attempt(self, attempt: int, best: dict, history: list, orig_ns: float, min_gain: float) -> dict:
        st = self.st
        ctx = self._cand_ctx(best, history)
        fix = None
        repair = None
        last: dict = {}
        max_fix = self.opts.get("fixRounds", 2)
        max_rep = self.opts.get("proofRepairs", 3)
        fixes = repairs = 0
        while True:
            c = dict(ctx)
            if fix:
                c["fix"] = fix
            if repair:
                c["repair"] = repair
            try:
                prop = self.proposer.complete_json(
                    _Ctx(self.stop, lambda d: self.emit("llm_thinking_delta", target=st.target, attempt=attempt, delta=d)),
                    P.cand_system(),
                    P.cand_user(c),
                    P.CAND_SCHEMA,
                    "candidate",
                )
            except Exception as e:  # noqa: BLE001
                return self._out("ERROR", attempt, "?", f"model call failed: {e}", best)
            code = _unfence(prop.get("code", ""))
            strategy = prop.get("strategy", "")
            self.emit("llm_proposal", target=st.target, attempt=attempt, strategy=strategy, risk=prop.get("risk"), observation=prop.get("observation"), responseToFeedback=prop.get("response_to_feedback"), code=code, fix=bool(fix), repairRound=repair["round"] if repair else 0)
            failed = self._checks_before_verus(attempt, code)
            if failed:
                stage, detail = failed
                if fixes < max_fix and stage in ("guard", "spec", "erasure", "compile"):
                    fixes += 1
                    fix = {"stage": stage, "detail": detail, "code": code}
                    repair = None
                    continue
                return self._out("REJECT", attempt, strategy, f"{stage}: {detail.splitlines()[0] if detail else ''}", best, detail=detail)
            b = self.stage("bench", lambda: ws.bench(st, on_log=self.on_log("bench"), stop=self.stop), target=st.target, attempt=attempt)
            if not b.get("ok"):
                return self._out("REJECT", attempt, strategy, "benchmark failed", best, detail=b.get("detail", ""))
            # compare against the original measured in the same run (ratios), not across runs
            rel = b["cand_ns"] / b["orig_ns"]
            best_rel = best["ns"] / orig_ns
            gain = (best_rel / rel - 1) * 100
            speed = f"{b['cand_ns']:.2f} ns vs original {b['orig_ns']:.2f} ns (x{1 / rel:.2f}), {gain:+.1f}% vs best"
            if rel > best_rel * (1 - min_gain / 100):
                return self._out("REJECT_SLOWER", attempt, strategy, f"not faster than the best by {min_gain}%: {speed}", best)
            # confirm: two more independent runs must also clear the bar (use the worst ratio)
            for k in range(self.opts.get("confirmRuns", 2)):
                c = self.stage(f"bench-confirm-{k + 1}", lambda: ws.bench(st, on_log=self.on_log("bench"), stop=self.stop), target=st.target, attempt=attempt)
                if not c.get("ok"):
                    return self._out("REJECT", attempt, strategy, "confirmation benchmark failed", best, detail=c.get("detail", ""))
                rel = max(rel, c["cand_ns"] / c["orig_ns"])
                if rel > best_rel * (1 - min_gain / 100):
                    return self._out("REJECT_SLOWER", attempt, strategy, f"the gain did not hold up in a confirmation run (worst x{1 / rel:.2f}): {speed}", best)
            speed = f"{b['cand_ns']:.2f} ns vs original {b['orig_ns']:.2f} ns; worst of 3 runs x{1 / rel:.2f}"
            v = self.stage("verus", lambda: _verdict(ws.verify(st, on_log=self.on_log("verus"), stop=self.stop)), target=st.target, attempt=attempt)
            if v.get("verdict") == "proved":
                nb = {"code": code, "ns": orig_ns * rel, "attempt": attempt, "speedup": 1 / rel, "bench": b, "strategy": strategy, "verus": _slim(v)}
                return self._out("ACCEPT", attempt, strategy, f"proved and faster: {speed}", nb)
            if repairs < max_rep:
                repairs += 1
                errs = "\n\n".join(m["text"] for m in v.get("messages", [])[:6]) or v.get("raw", "")[-5000:]
                repair = {"round": repairs, "max": max_rep, "code": code, "errors": errs, "speed": speed}
                fix = None
                continue
            return self._out("REJECT_UNPROVED", attempt, strategy, f"tests and benchmark passed ({speed}) but Verus did not prove it after {max_rep} repair rounds", best)

    def _checks_before_verus(self, attempt: int, code: str) -> Optional[tuple[str, str]]:
        st = self.st
        g = self.stage("guard", lambda: ws.guard(code, self.run_dir), target=st.target, attempt=attempt)
        if not g.get("ok"):
            return "guard", "\n".join(f"line {v.get('line')}: {v.get('msg')}" for v in g.get("violations", []))
        if not re.search(rf"\bfn\s+vopt_{re.escape(st.short)}\b", code):
            return "guard", f"the region must define `fn vopt_{st.short}`"
        # Code a maintainer would merge: exec lines (proof lines excluded) at most ~3x the original + 40.
        limit = 3 * self._orig_exec_lines + 40
        n = _exec_lines(code)
        if n > limit:
            return "guard", f"the candidate has {n} lines of executable code; the limit is {limit} (3x the original + 40). Use a const table or a loop instead of spelling cases out"
        ws.set_candidate(st, code)
        s = self.stage("spec", lambda: _spec_ok(ws.spec(st, True)), target=st.target, attempt=attempt)
        if not s.get("ok"):
            return "spec", s.get("detail", "")
        e = self.stage("erasure", lambda: _erasure_ok(ws.erasure(st, on_log=self.on_log("erasure"), stop=self.stop)), target=st.target, attempt=attempt)
        if not e.get("ok"):
            return ("compile" if e.get("compile") else "erasure"), e.get("detail", "")
        q = self.stage("equiv", lambda: ws.equiv(st, on_log=self.on_log("equiv"), stop=self.stop), target=st.target, attempt=attempt)
        if not q.get("ok"):
            return ("compile" if q.get("kind") == "compile" else "test"), q.get("detail", "")
        return None

    def _out(self, decision: str, attempt: int, strategy: str, outcome: str, best: dict, detail: str = "") -> dict:
        return {"decision": decision, "best": best, "hist": {"attempt": attempt, "strategy": strategy, "outcome": f"{decision}: {outcome}", "detail": detail[:3000]}}

    def _cand_ctx(self, best: dict, history: list) -> dict:
        st = self.st
        src = st.path(st.file).read_text()
        # surroundings: the file without the verus! blocks and the harness, clipped
        plain = re.sub(r"// ---- vopt harness.*", "", src, flags=re.S)
        callers = _rg(st, rf"\b{re.escape(st.short)}\s*\(")
        desc = "the original (no accepted candidate yet)" if best["attempt"] == 0 else f"attempt {best['attempt']}: x{best['speedup']:.2f} vs the original ({best.get('strategy', '')})"
        return {
            "pkg": st.pkg,
            "file": st.file,
            "target": st.target,
            "cand": st.cand_name,
            "min_gain": self.opts.get("minGainPct", 5),
            "verus_context": ws.verus_context(st),
            "surroundings": (plain[:12000] + ("\n…" if len(plain) > 12000 else "")) + "\n\nCall sites:\n" + callers,
            "harness": ws.harness_region(st),
            "best_desc": desc,
            "best_code": best["code"],
            "history": history,
        }

    # ---- finish: plain-Rust patch, crate tests

    def finalize(self, best: dict) -> dict:
        st = self.st
        e = ws.erasure(st)
        added = [a for a in e.get("added", [])]
        cand_key = st.cand_name
        cand_short = f"vopt_{st.short}"
        helpers_keys = []
        for a in added:
            fp = _fn_path(a)
            if fp and fp.rsplit("::", 1)[-1] != cand_short and fp not in helpers_keys:
                helpers_keys.append(fp)
        er = _vlab_erased(st, [cand_key] + helpers_keys)
        if not er.get("ok"):
            return {"ok": False, "detail": f"could not get the erased candidate: {er}"}
        fns = er["fns"]
        body = re.sub(rf"\bvopt_{re.escape(st.short)}\b", st.short, fns[cand_key])
        helpers = "\n".join(v for k, v in fns.items() if k != cand_key)
        final_root = self.run_dir / "final"
        pristine = ws.copy_file_from_src(st, st.file, self.run_dir / "pristine")
        out_file = final_root / st.file
        out_file.parent.mkdir(parents=True, exist_ok=True)
        tmp_body = self.run_dir / "erased_body.rs"
        tmp_body.write_text(body)
        args = ["crate-splice", "--file", str(pristine), "--fn", st.target, "--body", str(tmp_body), "--out", str(out_file)]
        if helpers.strip():
            tmp_extra = self.run_dir / "erased_helpers.rs"
            tmp_extra.write_text(helpers)
            args += ["--extra", str(tmp_extra)]
        from ..vlab import vlab

        sp = vlab(args)
        if not sp.get("ok"):
            return {"ok": False, "detail": f"splice failed: {sp.get('error')}"}
        # rustc's expansion has no comments and prettyplease formatting: put back comments that
        # sat right above lines the candidate kept, and rustfmt if the original was rustfmt-clean.
        out_file.write_text(restore_comments(pristine.read_text(), out_file.read_text()))
        _rustfmt_if_clean(pristine, out_file, Path(st.repo))
        out_file.write_text(keep_original_formatting(pristine.read_text(), out_file.read_text()))
        patch = subprocess.run(["git", "diff", "--no-index", "--", str(pristine), str(out_file)], capture_output=True, text=True).stdout
        patch = patch.replace(f"a{pristine}", f"a/{st.file}").replace(f"b{out_file}", f"b/{st.file}")
        patch = patch.replace(str(pristine), st.file).replace(str(out_file), st.file)
        (self.run_dir / f"{_slug(st.target)}.patch").write_text(patch)
        # the crate's own tests, on a fresh copy with only the patch applied
        tests = self._crate_tests(st, out_file)
        return {"ok": True, "patch": patch, "patchFile": str(self.run_dir / f"{_slug(st.target)}.patch"), "crateTests": tests}

    def _crate_tests(self, st: ws.State, new_file: Path) -> dict:
        if self.opts.get("skipCrateTests"):
            return {"ran": False}
        tdir = self.run_dir / "test-copy"
        if tdir.exists():
            shutil.rmtree(tdir)
        subprocess.run(["rsync", "-a", "--exclude", "target", "--exclude", ".git", f"{st.repo_src}/", f"{tdir}/"], check=True)
        shutil.copy2(new_file, tdir / st.file)
        env = ws._cargo_env(st.plain_target, tdir)
        from ..vlab import run_process

        def run(args):
            try:
                code, out, err = run_process(["cargo", *args], cwd=tdir, env=env, on_log=self.on_log("crate-tests"), stop=self.stop, timeout_s=3600)
            except TimeoutError:
                return {"ok": False, "summary": "timeout"}
            sums = re.findall(r"test result: .*", out + err)
            return {"ok": code == 0, "summary": "; ".join(sums[-6:]) or (err[-1500:] if code else "no tests"), "code": code}

        r = self.stage("crate-tests", lambda: run(["test", "-p", st.pkg, "--release"]), target=st.target)
        return r

    # ---- driver

    def run(self, targets: Optional[list[dict]] = None) -> dict:
        t0 = time.time()
        summary: dict = {"targets": []}
        try:
            if not self.setup():
                self.emit("run_finished", status="setup_failed", seconds=round(time.time() - t0, 1))
                return {"status": "setup_failed"}
            if not targets:
                targets = self.survey()
            for t in targets[: self.opts.get("maxTargets", 3)]:
                if self.stop.is_set():
                    break
                res = self.run_target(t)
                summary["targets"].append(res)
            status = "improved" if any(x.get("accepted") for x in summary["targets"]) else "no_improvement"
        except Exception as e:  # noqa: BLE001
            self.emit("run_error", error=f"{type(e).__name__}: {e}")
            status = "error"
        summary["status"] = status
        summary["seconds"] = round(time.time() - t0, 1)
        self.emit("run_finished", **summary)
        (self.run_dir / "summary.json").write_text(json.dumps(summary, indent=2))
        return summary

    def run_target(self, t: dict) -> dict:
        st = self.st
        # each target starts from the clean copy of its file
        ws.copy_file_from_src(st, t["file"], Path(st.repo))
        st.file, st.target = t["file"], t["fn"]
        st.save()
        self.emit("target_started", target=st.target, file=st.file, why=t.get("why_hot"), idea=t.get("idea"))
        lift = self.lift()
        res: dict = {"target": st.target, "file": st.file}
        if not lift["ok"]:
            res.update({"lifted": False, "reason": lift.get("unsuitable") or _first_fail(lift.get("stages", []))})
            self.emit("target_finished", **res)
            ws.copy_file_from_src(st, t["file"], Path(st.repo))
            return res
        res["lifted"] = True
        res["spec"] = next((s.get("target") for s in lift["stages"] if s["stage"] == "spec"), None)
        # proved for every input, or only for inputs meeting the target's requires (callers unchecked)
        res["proofScope"] = "conditional" if (res["spec"] or {}).get("requires") else "all-inputs"
        vblocks = ws.verus_context(st, limit=10**7)
        res["trustedSpecs"] = [n for n in ws.std_spec_names() if re.search(rf"\.{re.escape(n.split('::')[1])}\s*\(", vblocks)]
        opt = self.optimize()
        res.update({"accepted": opt.get("ok", False), "origNs": opt.get("origNs"), "history": [h["outcome"] for h in opt.get("history", [])]})
        if opt.get("ok"):
            b = opt["best"]
            res.update({"speedup": round(b["speedup"], 3), "bestNs": b["bench"]["cand_ns"], "strategy": b.get("strategy"), "verus": b.get("verus")})
            fin = self.finalize(b)
            res["final"] = {k: v for k, v in fin.items() if k != "patch"}
            res["patch"] = fin.get("patch")
            tests = fin.get("crateTests") or {}
            if not fin.get("ok") or (tests.get("ran", True) and not tests.get("ok")):
                res["accepted"] = False
                res["reason"] = "proved and faster, but the plain-Rust patch failed: " + (fin.get("detail") or str(tests.get("summary", ""))[-600:])
        self.emit("target_finished", **{k: v for k, v in res.items() if k != "patch"}, patchLines=len((res.get("patch") or "").splitlines()))
        # restore the file so the next target starts from a clean crate
        ws.copy_file_from_src(st, t["file"], Path(st.repo))
        return res


# ------------------------------------------------------------------ helpers


FATAL_AGENT = re.compile(r"spend limit|usage limit|limit reached|not logged in|please run /login|no credits remaining|insufficient_quota|AuthenticationError|PermissionDenied|invalid api key|api key has expired|\b401\b|\b403\b", re.I)


class FatalAPIError(RuntimeError):
    pass


def _check_agent(r: dict) -> None:
    """An agent that died on a billing/auth error did not find "nothing": stop the run."""
    if r.get("exit_status") not in ("Submitted",) and FATAL_AGENT.search(str(r.get("error") or "")):
        raise FatalAPIError(f"model API: {str(r.get('error'))[:300]}")


class _Ctx:
    def __init__(self, stop, on_thinking):
        self.stop = stop
        self.on_thinking = on_thinking


def _unfence(code: str) -> str:
    m = re.match(r"^\s*```[a-zA-Z]*\n(.*)\n```\s*$", code, re.S)
    return m.group(1) if m else code


def _slim(r: dict) -> dict:
    out = {}
    for k, v in (r or {}).items():
        if k in ("raw",):
            continue
        if isinstance(v, str) and len(v) > 4000:
            v = v[:4000] + "…"
        out[k] = v
    return out


def _verdict(v: dict) -> dict:
    return {"ok": v.get("verdict") == "proved", **v}


def _spec_ok(r: dict) -> dict:
    return {"ok": r["ok"], "detail": "\n".join(r.get("problems", [])), "target": r.get("target")}


def _erasure_ok(r: dict) -> dict:
    if r.get("error"):
        compile_err = "expansion failed" in r["error"]
        return {"ok": False, "compile": compile_err, "detail": r["error"][-6000:]}
    return {"ok": r["ok"], "detail": "\n".join(d["msg"] for d in r.get("diffs", [])[:8]), "added": r.get("added", [])}


def _first_fail(stages: list) -> str:
    b = next((s for s in stages if not s.get("ok")), None)
    return f"{b['stage']}: {(b.get('detail') or '')[:600]}" if b else "unknown"


def restore_comments(original: str, new: str) -> str:
    """Re-insert `//` comment blocks of `original` that the splice dropped: a comment block that
    directly precedes a code line which still appears (same text, stripped) in `new`, and is not
    already there, goes back right above that line, with that line's indentation."""
    o = original.splitlines()
    n = new.splitlines()
    n_strip = [l.strip() for l in n]
    inserts: dict[int, list[str]] = {}
    i = 0
    while i < len(o):
        if o[i].strip().startswith("//"):
            j = i
            while j < len(o) and o[j].strip().startswith("//"):
                j += 1
            block = [l.strip() for l in o[i:j]]
            if j < len(o) and o[j].strip() and block[0] not in n_strip:
                anchor = o[j].strip()
                hits = [k for k, l in enumerate(n_strip) if l == anchor]
                if len(hits) == 1:
                    k = hits[0]
                    indent = n[k][: len(n[k]) - len(n[k].lstrip())]
                    inserts.setdefault(k, []).extend(indent + b for b in block)
            i = j
        else:
            i += 1
    out = []
    for k, line in enumerate(n):
        out.extend(inserts.get(k, []))
        out.append(line)
    return "\n".join(out) + ("\n" if new.endswith("\n") else "")


def keep_original_formatting(original: str, new: str) -> str:
    """Where a changed group of lines equals the original's ignoring whitespace (the splice
    reprints code), keep the original lines, so the patch only shows real changes."""
    import difflib

    o, n = original.splitlines(), new.splitlines()
    sq = lambda ls: re.sub(r"\s+", "", "".join(ls))

    def block(a: list[str], b: list[str]) -> list[str]:
        """Inside a replaced block, find a window of old lines equal (ignoring whitespace) to a
        window of new lines; keep the old text for it and recurse on both sides."""
        if not a or not b:
            return b
        if sq(a) == sq(b):
            return a
        for p in range(min(len(a), 12), 0, -1):
            for i in range(len(a) - p + 1):
                target = sq(a[i : i + p])
                if not target:
                    continue
                for j in range(len(b)):
                    acc = ""
                    for q in range(1, min(len(b) - j, 24) + 1):
                        acc += re.sub(r"\s+", "", b[j + q - 1])
                        if acc == target:
                            return block(a[:i], b[:j]) + a[i : i + p] + block(a[i + p :], b[j + q :])
                        if len(acc) >= len(target):
                            break
        return b

    out: list[str] = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(a=o, b=n, autojunk=False).get_opcodes():
        out.extend(block(o[i1:i2], n[j1:j2]) if tag == "replace" else n[j1:j2])
    return "\n".join(out) + ("\n" if new.endswith("\n") else "")


def _rustfmt_if_clean(pristine: Path, out_file: Path, repo: Path) -> None:
    edition = "2021"
    try:
        m = re.search(r'edition\s*=\s*"(\d+)"', (repo / "Cargo.toml").read_text())
        if m:
            edition = m.group(1)
    except OSError:
        pass
    cfg = next((repo / n for n in ("rustfmt.toml", ".rustfmt.toml") if (repo / n).exists()), None)
    args = ["rustfmt", "--edition", edition] + (["--config-path", str(cfg)] if cfg else [])
    chk = subprocess.run(args + ["--check", str(pristine)], capture_output=True, cwd=repo)
    if chk.returncode == 0:
        subprocess.run(args + [str(out_file)], capture_output=True, cwd=repo)


def _exec_lines(code: str) -> int:
    """Non-blank lines outside proof blocks, asserts, invariants and specs (rough, conservative)."""
    n, depth = 0, 0
    for line in code.splitlines():
        t = line.strip()
        if depth:
            depth += t.count("{") - t.count("}")
            continue
        if not t or t.startswith("//"):
            continue
        if re.match(r"(proof\s*\{|assert\b|(pub\s+)?(open\s+|closed\s+)?(spec|proof)\s+fn\b|broadcast\b)", t):
            depth = max(0, t.count("{") - t.count("}"))
            continue
        if re.match(r"(requires|ensures|invariant|decreases|recommends)\b", t):
            continue
        n += 1
    return n


def _slug(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]+", "_", s)


def _rg(st: ws.State, pattern: str) -> str:
    try:
        out = subprocess.run(["rg", "-n", "--no-heading", "-g", "*.rs", pattern, st.pkg_dir], cwd=st.repo, capture_output=True, text=True, timeout=30).stdout
    except Exception:  # noqa: BLE001
        return ""
    lines = [l for l in out.splitlines() if "vopt_" not in l][:25]
    return "\n".join(l[:220] for l in lines)


def _fn_path(added_key: str) -> Optional[str]:
    """`mod::fn vopt_x` -> `mod::vopt_x`; `mod::impl Foo fn vopt_x` -> `Foo::vopt_x`."""
    m = re.match(r"^(.*?)impl(?:<[^>]*>)?\s+([A-Za-z0-9_]+)(?:<[^>]*>)?\s+fn\s+(\w+)", added_key)
    if m:
        return f"{m.group(2)}::{m.group(3)}"
    m = re.match(r"^(.*?)(?:fn|const|static)\s+(\w+)$", added_key)
    if m:
        return f"{m.group(1)}{m.group(2)}"
    return None


def _vlab_erased(st: ws.State, names: list[str]) -> dict:
    from ..vlab import vlab

    args = ["crate-erased", "--dir", st.repo, "--pkg", st.pkg]
    for n in names:
        args += ["--fn", n]
    return vlab(args, target_dir=Path(st.plain_target))
