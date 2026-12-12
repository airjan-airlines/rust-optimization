"""One optimization run over a pasted module (port of orchestrator/src/run.ts).

contract check -> workspace -> setup (Verus: lifted reference; Kani: reference sanity proofs)
-> attempts (LLM, guard, compile, proptest, bench, proof) -> summary.

The run never prints: it reports through `emit(event)`.
"""
from __future__ import annotations

import difflib
import json
import re
import shutil
import threading
import time
from pathlib import Path
from typing import Callable, Optional

from .apierr import is_fatal_api_error
from .edgecases import edge_case_gap
from .paths import CORPUS, WORK
from .proposers.base import LiftContext, ProposeContext, Proposer
from .vlab import Aborted, vlab

DEFAULT_OPTIONS: dict = {
    "maxAttempts": 6,
    "plateau": 3,
    "minGainPct": 5,
    "maxRegressPct": 5,
    "kaniTimeoutSec": 600,
    "proptestCases": 10_000,
    "proposer": "openai",
    "style": "default",
    "prover": "verus",
    "proofRepairs": 6,
    "liftAttempts": 8,
    "verusRlimit": 30,
    "verusTimeoutSec": 300,
}

_HEADER = re.compile(r"^use vstd::prelude::\*; use crate::types::\*; (use crate::vref::\*; )?")


def unheader(s: str) -> str:
    """Strip the header vlab adds to installed modules."""
    return re.sub(r"^use crate::types::\*; ", "", _HEADER.sub("", s))


def two_files_patch(a_name: str, b_name: str, a: str, b: str) -> str:
    return "".join(difflib.unified_diff(a.splitlines(keepends=True), b.splitlines(keepends=True), a_name, b_name))


def now_ms() -> int:
    return int(time.time() * 1000)


class Run:
    def __init__(
        self,
        run_id: str,
        source: str,
        opts: dict,
        proposer: Proposer,
        versions: dict,
        emit: Callable[[dict], None],
        corpus_id: Optional[str] = None,
    ):
        self.id = run_id
        self.source = source
        self.opts = opts
        self.proposer = proposer
        self.versions = versions
        self.corpus_id = corpus_id
        self.ws = WORK / run_id
        self.target = self.ws / "target"
        self._emit = emit
        self.stop_event = threading.Event()
        self.stop_reason: Optional[str] = None
        self.fatal: Optional[str] = None
        # run state
        self.entries: list = []
        self.attempt_count = 0
        self.accepted = 0
        self.cex_caught = 0
        self.ref_ns: dict = {}
        self.best_ns: dict = {}
        self.proof_ms: dict = {}
        self.changed_fns: set = set()
        self.tested_only: set = set()
        self.best_code = ""
        self.best_bench: Optional[list] = None
        self.best_attempt: Optional[int] = None
        self.history: list = []
        self.llm_calls = 0
        self.verus: Optional[dict] = None

    # ------------------------------------------------------------ plumbing

    def emit(self, e: dict) -> None:
        self._emit({**{k: v for k, v in e.items() if v is not None}, "ts": now_ms()})

    def stop(self, reason: str = "stopped by user") -> None:
        self.stop_reason = reason
        self.stop_event.set()

    def _call(self, args: list[str], attempt: int = 0, stage: Optional[str] = None, fn: Optional[str] = None, timeout_s: Optional[float] = None) -> dict:
        on_log = (lambda line: self.emit({"t": "stage_log", "attempt": attempt, "stage": stage, "fn": fn, "line": line})) if stage else None
        return vlab(args, on_log=on_log, stop=self.stop_event, timeout_s=timeout_s, target_dir=self.target)

    def _thinking(self, attempt: int) -> Callable[[str], None]:
        return lambda text: self.emit({"t": "llm_thinking_delta", "attempt": attempt, "text": text})

    def _summary_fns(self) -> list:
        out = []
        for e in self.entries:
            n = e["name"]
            r = self.ref_ns.get(n)
            changed = n in self.changed_fns
            f = self.best_ns.get(n, r) if changed else r
            evidence = "unchanged" if not changed else ("tested_only" if n in self.tested_only else "proved")
            out.append(
                {"fn": n, "refNs": r, "finalNs": f, "speedup": (r / f) if r and f else None, "proofMs": self.proof_ms.get(n, 0), "changed": changed, "evidence": evidence}
            )
        return out

    def _finish(self, t0: int, s: dict) -> dict:
        summary = {**s, "durationMs": now_ms() - t0}
        shutil.rmtree(self.target, ignore_errors=True)
        self.emit({"t": "run_finished", "summary": summary})
        return summary

    def _partial(self, outcome: str, reason: str) -> dict:
        return {
            "outcome": outcome,
            "reason": reason,
            "attempts": self.attempt_count,
            "accepted": self.accepted,
            "counterexamplesCaught": self.cex_caught,
            "perFn": self._summary_fns(),
            "bestCode": self.best_code,
        }

    # ------------------------------------------------------------ entry

    def start(self) -> dict:
        t0 = now_ms()
        self.emit({"t": "run_started", "runId": self.id, "source": self.source, "corpusId": self.corpus_id, "options": self.opts, "versions": self.versions})
        try:
            return self._main(t0)
        except Aborted:
            return self._finish(t0, self._partial("stopped", self.stop_reason or "stopped"))
        except Exception as e:  # noqa: BLE001
            if self.stop_event.is_set():
                return self._finish(t0, self._partial("stopped", self.stop_reason or "stopped"))
            return self._finish(t0, self._partial("error", str(e)))

    def _main(self, t0: int) -> dict:
        o = self.opts
        self.ws.mkdir(parents=True, exist_ok=True)
        paste = self.ws.parent / f"{self.id}.paste.rs"
        paste.write_text(self.source)

        prover = o.get("prover", "verus")
        gen = self._call(["gen", "--paste", str(paste), "--out", str(self.ws), "--prover", prover])
        self.emit({"t": "contract_result", "ok": gen["ok"], "entries": gen.get("entries") or [], "violations": gen.get("violations") or []})
        if not gen["ok"]:
            return self._finish(
                t0, {"outcome": "contract_failed", "reason": f"{len(gen['violations'])} contract violation(s)", "attempts": 0, "accepted": 0, "counterexamplesCaught": 0, "perFn": []}
            )
        self.entries = gen["entries"]
        self.emit({"t": "workspace_result", "ok": True})
        analysis = json.loads((self.ws / "vlab.json").read_text())
        types_rs = analysis.get("typesRs", "")
        reference = self.source
        self.best_code = reference

        if prover == "verus":
            why = self._setup_verus(types_rs)
            if why:
                return self._finish(
                    t0,
                    {"outcome": "setup_failed", "reason": why, "attempts": 0, "accepted": 0, "counterexamplesCaught": 0, "perFn": [], "llmCalls": self.llm_calls, "prover": prover},
                )
            return self._loop(t0, reference, types_rs)

        # Kani: reference sanity proofs (panic-free, loop-bounded). A timeout only means Kani
        # cannot handle it at these bounds: that function is then "tested only".
        self.emit({"t": "setup_started", "fns": [e["name"] for e in self.entries]})
        ref_sanity = []
        for e in self.entries:
            d = self._call(["verify", "--ws", str(self.ws), "--fn", e["name"], "--sanity", "--timeout", str(o["kaniTimeoutSec"])], 0, "kani", e["name"])
            ref_sanity.append({**d, "kind": "kani", "fn": e["name"]})
            if d["verdict"] == "timeout":
                self.tested_only.add(e["name"])
            elif d["verdict"] != "proved":
                break
        ok = len(ref_sanity) == len(self.entries) and all(d["verdict"] in ("proved", "timeout") for d in ref_sanity)
        self.emit({"t": "setup_result", "ok": ok, "refSanity": ref_sanity})
        if not ok:
            bad = next(d for d in ref_sanity if d["verdict"] not in ("proved", "timeout"))
            extra = f" ({bad['counterexample']['failedProperty']})" if bad.get("counterexample") else (f" ({bad['reason']})" if bad.get("reason") else "")
            return self._finish(
                t0,
                {
                    "outcome": "setup_failed",
                    "reason": f"the reference itself fails Kani for `{bad['fn']}`: {bad['verdict']}{extra}",
                    "attempts": 0,
                    "accepted": 0,
                    "counterexamplesCaught": 0,
                    "perFn": [],
                },
            )
        return self._loop(t0, reference, types_rs)

    def _loop(self, t0: int, reference: str, types_rs: str) -> dict:
        o = self.opts
        since_accept = 0
        stop_why = f"reached the attempt budget ({o['maxAttempts']})"
        for attempt in range(1, o["maxAttempts"] + 1):
            self.attempt_count = attempt
            rec = self._attempt_verus(attempt, reference, types_rs) if self.verus is not None else self._attempt_kani(attempt, reference, types_rs)
            self.history.append(rec)
            if rec["verdict"] == "accept":
                self.accepted += 1
                since_accept = 0
            else:
                since_accept += 1
            if self.fatal:
                stop_why = self.fatal
                break
            if o["plateau"] > 0 and self.accepted > 0 and since_accept >= o["plateau"]:
                stop_why = f"plateau: {since_accept} attempts in a row without improving on the best version"
                self.emit({"t": "decision", "attempt": attempt, "action": "give_up", "reason": f"Stopping early: {stop_why}."})
                break
        last = self.history[-1] if self.history else None
        if stop_why.startswith("reached") and last and last["verdict"] != "accept":
            self.emit({"t": "decision", "attempt": self.attempt_count, "action": "give_up", "reason": f"Stopping: {stop_why}."})
        s = self._partial("improved" if self.accepted > 0 else "no_improvement", stop_why)
        s.update({"llmCalls": self.llm_calls, "prover": "verus" if self.verus is not None else "kani"})
        return self._finish(t0, s)

    # ------------------------------------------------------------ Verus setup

    def _try_install_vref(self, code: str, round_: int) -> dict:
        o = self.opts
        f = self.ws / f"vref_{round_}.rs"
        f.write_text(code)
        self.emit({"t": "stage_started", "attempt": 0, "stage": "guard", "fn": "vref"})
        ts = now_ms()
        r = self._call(["vref", "--ws", str(self.ws), "--file", str(f)], 0, "guard", "vref")
        self.emit({"t": "stage_result", "attempt": 0, "stage": "guard", "fn": "vref", "ok": r["ok"], "ms": now_ms() - ts, "detail": {"kind": "guard", "violations": r.get("violations") or []}})
        if not r["ok"]:
            return {"ok": False, "violations": r.get("violations")}
        self.emit({"t": "stage_started", "attempt": 0, "stage": "verus", "fn": "vref"})
        ts = now_ms()
        d = self._call(
            ["verus", "--ws", str(self.ws), "--module", "vref", "--timeout", str(o.get("verusTimeoutSec", 300)), "--rlimit", str(o.get("verusRlimit", 30))], 0, "verus", "vref"
        )
        detail = {**d, "kind": "verus", "round": round_}
        self.emit({"t": "stage_result", "attempt": 0, "stage": "verus", "fn": "vref", "ok": d["verdict"] == "proved", "ms": now_ms() - ts, "detail": detail})
        return {"ok": d["verdict"] == "proved", "detail": detail, "info": r.get("verus")}

    def _setup_verus(self, types_rs: str) -> Optional[str]:
        """Install the lifted reference (corpus file or LLM lifting) and prove it. Returns a failure reason."""
        o = self.opts
        self.emit({"t": "setup_started", "fns": [e["name"] for e in self.entries]})
        corpus_vref = CORPUS / self.corpus_id / "verus" / "vref.rs" if self.corpus_id else None
        lifted, rounds, info, last, vref_code = "none", 0, None, None, ""
        if corpus_vref is not None and corpus_vref.exists():
            vref_code = corpus_vref.read_text()
            r = self._try_install_vref(vref_code, 0)
            last = r.get("detail")
            if not r["ok"]:
                if r.get("violations"):
                    why = "; ".join(v["msg"] for v in r["violations"])
                else:
                    why = f"Verus: {last and last['verdict']} ({', '.join(last['failedFns']) if last else ''})"
                self.emit({"t": "setup_result", "ok": False, "refSanity": [], "verus": {"proved": [], "testedOnly": [], "lifted": "corpus", "liftRounds": 0, "detail": last}})
                return f"the corpus lifted reference does not verify: {why[:600]}"
            info, lifted = r["info"], "corpus"
        elif self.proposer.can_lift:
            max_rounds = o.get("liftAttempts", 8)
            previous = None
            for round_ in range(1, max_rounds + 1):
                rounds = round_
                self.emit({"t": "stage_started", "attempt": 0, "stage": "lift"})
                tl = now_ms()
                try:
                    self.llm_calls += 1
                    p = self.proposer.lift(
                        LiftContext(self.source, self.entries, types_rs, round_, max_rounds, self.stop_event, self._thinking(0), previous)
                    )
                except Exception as e:  # noqa: BLE001
                    if self.stop_event.is_set():
                        raise Aborted()
                    self.emit({"t": "stage_result", "attempt": 0, "stage": "lift", "ok": False, "ms": now_ms() - tl, "detail": {"kind": "llm", "error": str(e), "model": self.proposer.model}})
                    if is_fatal_api_error(e):
                        return f"the model API refused the request ({e})"
                    continue
                self.emit({"t": "stage_result", "attempt": 0, "stage": "lift", "ok": True, "ms": now_ms() - tl, "detail": {"kind": "llm", "model": self.proposer.model}})
                r = self._try_install_vref(p["code"], round_)
                last = r.get("detail")
                if r["ok"]:
                    info, vref_code, lifted = r["info"], p["code"], "llm"
                    break
                previous = {"code": p["code"], "violations": r.get("violations"), "detail": r.get("detail")}
        if not info:
            # No verified lifted reference: every entry is checked by tests only.
            self.verus = {"vref": self.source, "proved": [], "testedOnly": [e["name"] for e in self.entries], "specs": {}}
        else:
            self.verus = {"vref": vref_code, "proved": info["proved"], "testedOnly": info["testedOnly"], "specs": info["specs"]}
            self.best_code = vref_code
        self.tested_only.update(self.verus["testedOnly"])
        self.emit(
            {
                "t": "setup_result",
                "ok": True,
                "refSanity": [],
                "verus": {"proved": self.verus["proved"], "testedOnly": self.verus["testedOnly"], "lifted": lifted, "liftRounds": rounds, "detail": last},
            }
        )
        return None

    # ------------------------------------------------------------ attempts

    def _record(self, attempt: int, proposal: Optional[dict], action: str, reason: str, **extra) -> dict:
        self.emit(
            {"t": "decision", "attempt": attempt, "action": action, "reason": reason, "failedStage": extra.get("failedStage"), "edgeCaseGap": extra.get("edgeCaseGap")}
        )
        return {
            "attempt": attempt,
            "strategy": (proposal or {}).get("strategy", ""),
            "edgeCases": (proposal or {}).get("edge_cases_considered", []),
            "verdict": action,
            "reason": reason,
            "failedStage": extra.get("failedStage"),
            "counterexample": extra.get("counterexample"),
            "feedback": extra.get("feedback"),
            "code": (proposal or {}).get("code", ""),
        }

    def _llm(self, attempt: int, ctx: ProposeContext) -> tuple[Optional[dict], Optional[dict]]:
        """Ask the proposer. Returns (proposal, None) or (None, failure record)."""
        self.emit({"t": "stage_started", "attempt": attempt, "stage": "llm"})
        tl = now_ms()
        try:
            self.llm_calls += 1
            proposal = self.proposer.propose(ctx)
        except Exception as e:  # noqa: BLE001
            if self.stop_event.is_set():
                raise Aborted()
            self.emit({"t": "stage_result", "attempt": attempt, "stage": "llm", "ok": False, "ms": now_ms() - tl, "detail": {"kind": "llm", "error": str(e), "model": self.proposer.model}})
            if is_fatal_api_error(e):
                # Retrying cannot help (no credits, bad key): stop the run, keep what was accepted.
                self.fatal = f"the model API refused the request ({e})"
                return None, self._record(attempt, None, "give_up", f"Stopping: {self.fatal}", failedStage="llm")
            return None, self._record(attempt, None, "retry", f"The model did not return a valid proposal: {e}", failedStage="llm")
        usage = dict(self.proposer.usage) if getattr(self.proposer, "usage", None) else None
        self.emit({"t": "stage_result", "attempt": attempt, "stage": "llm", "ok": True, "ms": now_ms() - tl, "detail": {"kind": "llm", "model": self.proposer.model, "usage": usage}})
        return proposal, None

    def _guard(self, attempt: int, cand: Path) -> dict:
        self.emit({"t": "stage_started", "attempt": attempt, "stage": "guard"})
        ts = now_ms()
        g = self._call(["guard", "--ws", str(self.ws), "--candidate", str(cand)], attempt, "guard")
        self.emit({"t": "stage_result", "attempt": attempt, "stage": "guard", "ok": g["ok"], "ms": now_ms() - ts, "detail": {"kind": "guard", "violations": g.get("violations", [])}})
        return g

    def _compile(self, attempt: int) -> dict:
        self.emit({"t": "stage_started", "attempt": attempt, "stage": "compile"})
        ts = now_ms()
        b = self._call(["build", "--ws", str(self.ws)], attempt, "compile")
        self.emit({"t": "stage_result", "attempt": attempt, "stage": "compile", "ok": b["ok"], "ms": now_ms() - ts, "detail": {"kind": "compile", "errors": b.get("errors", [])}})
        return b

    def _proptest(self, attempt: int) -> Optional[dict]:
        """Run the differential tests. Returns the first failure or None."""
        o = self.opts
        for e in self.entries:
            self.emit({"t": "stage_started", "attempt": attempt, "stage": "proptest", "fn": e["name"]})
        ts = now_ms()
        pt = self._call(["test", "--ws", str(self.ws), "--cases", str(o["proptestCases"])], attempt, "proptest")
        fail = None
        for e in self.entries:
            r = next((x for x in pt.get("perFn", []) if x["fn"] == e["name"]), None)
            ok = bool(r and r.get("ok"))
            detail = {
                "kind": "proptest",
                "cases": (r or {}).get("cases", o["proptestCases"]),
                "counterexample": (r or {}).get("counterexample"),
                "abort": (r or {}).get("abort"),
                "error": None if r else pt.get("error", "no result"),
            }
            self.emit({"t": "stage_result", "attempt": attempt, "stage": "proptest", "fn": e["name"], "ok": ok, "ms": (r or {}).get("ms", now_ms() - ts), "detail": {k: v for k, v in detail.items() if v is not None}})
            if not ok and fail is None:
                fail = {"fn": e["name"], "cex": (r or {}).get("counterexample"), "why": (r or {}).get("abort") or pt.get("error") or "outputs differ"}
        return fail

    def _bench(self, attempt: int) -> dict:
        o = self.opts
        for e in self.entries:
            self.emit({"t": "stage_started", "attempt": attempt, "stage": "bench", "fn": e["name"]})
        ts = now_ms()
        bench = self._call(["bench", "--ws", str(self.ws), "--min-gain", str(o["minGainPct"]), "--max-regress", str(o["maxRegressPct"])], attempt, "bench")
        bms = now_ms() - ts
        for e in self.entries:
            r = next((x for x in bench.get("perFn", []) if x["fn"] == e["name"]), None)
            if r and r.get("refNs") and e["name"] not in self.ref_ns:
                self.ref_ns[e["name"]] = r["refNs"]
            fn_ok = bool(r and r.get("ok")) and (r.get("changed") is False or (r.get("gainPct") or 0) >= -o["maxRegressPct"])
            self.emit(
                {
                    "t": "stage_result",
                    "attempt": attempt,
                    "stage": "bench",
                    "fn": e["name"],
                    "ok": fn_ok,
                    "ms": bms,
                    "detail": {"kind": "bench", "perFn": [r] if r else [], "faster": bench["faster"], "reason": bench["reason"]},
                }
            )
        return bench

    @staticmethod
    def _bench_table(bench: dict) -> str:
        rows = []
        for x in bench.get("perFn", []):
            ch = "unchanged" if x.get("changed") is False else f"{'+' if (x.get('gainPct') or 0) > 0 else ''}{x.get('gainPct')}%"
            rows.append(f"- {x['fn']}: best {x.get('bestNs', 0):.3f} ns, yours {x.get('candNs', 0):.3f} ns ({ch})")
        return "\n".join(rows)

    def _cex_reason(self, fail: dict, label: str) -> str:
        c = fail.get("cex")
        if c:
            return f"{label} found an input where `{fail['fn']}` differs: {c['input']} → expected {c['expected']}, got {c['got']}."
        return f"{label} failed for `{fail['fn']}`: {fail['why']}"

    def _context(self, attempt: int, reference: str, types_rs: str, repair: Optional[dict] = None) -> ProposeContext:
        return ProposeContext(
            attempt=attempt,
            reference=reference,
            entries=self.entries,
            frozen_types=types_rs,
            best={"code": self.best_code, "bench": self.best_bench, "attempt": self.best_attempt},
            history=self.history,
            stop=self.stop_event,
            on_thinking=self._thinking(attempt),
            prover="verus" if self.verus is not None else "kani",
            verus=self.verus,
            repair=repair,
        )

    def _attempt_verus(self, attempt: int, reference: str, types_rs: str) -> dict:
        """Propose, then guard, compile, tests, bench, Verus; failed proofs get repair rounds."""
        o = self.opts
        max_rounds = o.get("proofRepairs", 6) if self.proposer.can_repair else 0
        self.emit({"t": "attempt_started", "attempt": attempt})
        proposal: Optional[dict] = None
        repair: Optional[dict] = None
        for round_ in range(0, max_rounds + 1):
            proposal, failed = self._llm(attempt, self._context(attempt, reference, types_rs, repair))
            if failed:
                return failed
            assert proposal is not None
            prev = repair["code"] if repair else ((self.history[-1]["code"] or self.best_code) if self.history else self.best_code)
            self.emit(
                {
                    "t": "llm_proposal",
                    "attempt": attempt,
                    "proposal": proposal,
                    "round": round_,
                    "diff": two_files_patch("reference.rs", "candidate.rs", reference, proposal["code"]),
                    "diffVsPrev": two_files_patch("previous.rs", "candidate.rs", prev, proposal["code"]),
                    "prevCode": prev,
                }
            )
            can_repair = round_ < max_rounds

            def next_round(**r) -> dict:
                return {**r, "round": round_ + 1, "maxRounds": max_rounds}

            cand = self.ws / (f"attempt_{attempt}" + (f"_r{round_}" if round_ else "") + ".rs")
            cand.write_text(proposal["code"])
            g = self._guard(attempt, cand)
            if not g["ok"]:
                all_v = "\n".join(f"- line {x['line']} [{x['rule']}]: {x['msg']}" for x in g["violations"])
                if round_ > 0 and can_repair:
                    repair = next_round(code=proposal["code"], detail=None, violations=g["violations"])
                    continue
                v = "; ".join(f"line {x['line']}: [{x['rule']}] {x['msg']}" for x in g["violations"][:5])
                return self._record(attempt, proposal, "retry", f"Rejected by guardrails: {v}", failedStage="guard", feedback=all_v)

            b = self._compile(attempt)
            if not b["ok"]:
                rendered = "\n".join(x.get("rendered") or x.get("msg", "") for x in b["errors"])[:6000]
                if round_ > 0 and can_repair:
                    repair = next_round(code=proposal["code"], detail=None, compile=rendered)
                    continue
                first = b["errors"][0] if b["errors"] else {}
                at = f" at line {first['line']}" if first.get("line") else ""
                return self._record(attempt, proposal, "retry", f"Compile error{at}: {first.get('msg', 'unknown')}", failedStage="compile", feedback=rendered)

            fail = self._proptest(attempt)
            if fail:
                if fail.get("cex"):
                    self.cex_caught += 1
                c = fail.get("cex")
                return self._record(
                    attempt,
                    proposal,
                    "retry",
                    self._cex_reason(fail, "Tests"),
                    failedStage="proptest",
                    counterexample=c,
                    edgeCaseGap=edge_case_gap(c, proposal["edge_cases_considered"]) if c else None,
                )

            bench = self._bench(attempt)
            if not bench["faster"]:
                return self._record(attempt, proposal, "reject_slower", f"Not faster than the current best: {bench['reason']}.", failedStage="bench", feedback=self._bench_table(bench))

            self.emit({"t": "stage_started", "attempt": attempt, "stage": "verus"})
            ts = now_ms()
            d = self._call(
                ["verus", "--ws", str(self.ws), "--module", "candidate", "--timeout", str(o.get("verusTimeoutSec", 300)), "--rlimit", str(o.get("verusRlimit", 30))],
                attempt,
                "verus",
            )
            detail = {**d, "kind": "verus", "round": round_}
            self.emit({"t": "stage_result", "attempt": attempt, "stage": "verus", "ok": d["verdict"] == "proved", "ms": now_ms() - ts, "detail": detail})
            if d["verdict"] != "proved":
                if can_repair:
                    repair = next_round(code=proposal["code"], detail=detail)
                    continue
                msgs = "\n\n".join(m["text"] for m in d.get("messages", []))[:6000] or (d.get("raw") or "")[-3000:]
                failing = f": {', '.join(d['failedFns'])}" if d.get("failedFns") else ""
                return self._record(
                    attempt, proposal, "retry", f"Verus could not prove the candidate ({d['verdict']}{failing}) after {round_} repair round(s).", failedStage="verus", feedback=msgs
                )

            # Accept: verified, tested and faster.
            self._call(["promote", "--ws", str(self.ws)])
            self.best_code = proposal["code"]
            self.best_bench = bench["perFn"]
            self.best_attempt = attempt
            changed = []
            for r in bench["perFn"]:
                self.best_ns[r["fn"]] = r["candNs"]
                self.ref_ns[r["fn"]] = r["refNs"]
                if r.get("changed") is not False:
                    self.changed_fns.add(r["fn"])
                    changed.append(r["fn"])
            for e in self.entries:
                if e["name"] in changed and e["name"] not in self.tested_only:
                    self.proof_ms[e["name"]] = self.proof_ms.get(e["name"], 0) + d.get("wallMs", 0)
            faster = re.sub(r"^faster: ", "", bench["reason"])
            proved = [f"`{f}`" for f in changed if f not in self.tested_only]
            tested = [f"`{f}`" for f in changed if f in self.tested_only]
            parts = [p for p in (
                f"verified equal to the original for every input (Verus): {', '.join(proved)}" if proved else "",
                f"tested only (no spec in the reference): {', '.join(tested)}" if tested else "",
            ) if p]
            after = f" after {round_} proof repair round(s)" if round_ else ""
            return self._record(attempt, proposal, "accept", f"Accepted and faster ({faster}){after}. {'; '.join(parts)}.")
        return self._record(attempt, proposal, "retry", "Out of proof-repair rounds.", failedStage="verus")

    def _attempt_kani(self, attempt: int, reference: str, types_rs: str) -> dict:
        o = self.opts
        self.emit({"t": "attempt_started", "attempt": attempt})
        proposal, failed = self._llm(attempt, self._context(attempt, reference, types_rs))
        if failed:
            return failed
        assert proposal is not None
        prev = (self.history[-1]["code"] or self.best_code) if self.history else reference
        self.emit(
            {
                "t": "llm_proposal",
                "attempt": attempt,
                "proposal": proposal,
                "diff": two_files_patch("reference.rs", "candidate.rs", reference, proposal["code"]),
                "diffVsPrev": two_files_patch("previous.rs", "candidate.rs", prev, proposal["code"]),
                "prevCode": prev,
            }
        )
        cand = self.ws / f"attempt_{attempt}.rs"
        cand.write_text(proposal["code"])
        g = self._guard(attempt, cand)
        if not g["ok"]:
            v = "; ".join(f"line {x['line']}: [{x['rule']}] {x['msg']}" for x in g["violations"][:5])
            all_v = "\n".join(f"- line {x['line']} [{x['rule']}]: {x['msg']}" for x in g["violations"])
            return self._record(attempt, proposal, "retry", f"Rejected by guardrails: {v}", failedStage="guard", feedback=all_v)
        b = self._compile(attempt)
        if not b["ok"]:
            first = b["errors"][0] if b["errors"] else {}
            rendered = "\n".join(x.get("rendered") or x.get("msg", "") for x in b["errors"])[:4000]
            at = f" at line {first['line']}" if first.get("line") else ""
            return self._record(attempt, proposal, "retry", f"Compile error{at}: {first.get('msg', 'unknown')}", failedStage="compile", feedback=rendered)
        fail = self._proptest(attempt)
        if fail:
            if fail.get("cex"):
                self.cex_caught += 1
            c = fail.get("cex")
            return self._record(
                attempt, proposal, "retry", self._cex_reason(fail, "Property tests"), failedStage="proptest", counterexample=c,
                edgeCaseGap=edge_case_gap(c, proposal["edge_cases_considered"]) if c else None,
            )
        bench = self._bench(attempt)
        if not bench["faster"]:
            return self._record(attempt, proposal, "reject_slower", f"Not faster than the current best: {bench['reason']}.", failedStage="bench", feedback=self._bench_table(bench))

        proofs = []
        tested_only_changed = []
        for e in self.entries:
            n = e["name"]
            self.emit({"t": "stage_started", "attempt": attempt, "stage": "kani", "fn": n})
            ts = now_ms()
            if n in self.tested_only:
                changed = next((x for x in bench["perFn"] if x["fn"] == n), {}).get("changed") is not False
                if changed:
                    tested_only_changed.append(n)
                reason = (
                    "Kani could not finish the reference's own proof at these bounds, so this function is accepted on property tests alone"
                    if changed
                    else "unchanged from the current best version; Kani could not finish the reference's own proof at these bounds"
                )
                skipped = {"kind": "kani", "harness": f"equiv_{n}", "verdict": "skipped", "checks": [], "solver": "none", "solveMs": 0, "reason": reason}
                self.emit({"t": "stage_result", "attempt": attempt, "stage": "kani", "fn": n, "ok": True, "ms": 0, "detail": skipped})
                proofs.append(skipped)
                continue
            d = self._call(["verify", "--ws", str(self.ws), "--fn", n, "--timeout", str(o["kaniTimeoutSec"])], attempt, "kani", n)
            detail = {**d, "kind": "kani"}
            self.emit({"t": "stage_result", "attempt": attempt, "stage": "kani", "fn": n, "ok": d["verdict"] == "proved", "ms": now_ms() - ts, "detail": detail})
            proofs.append(detail)
            if d["verdict"] != "proved":
                c = d.get("counterexample")
                if c:
                    self.cex_caught += 1
                v = d["verdict"]
                if v == "counterexample" and c:
                    why = f"Kani found a counterexample for `{n}` ({c['failedProperty']}): {c['input']} → expected {c['expected']}, got {c['got']}."
                elif v == "timeout":
                    why = f"Kani timed out on `{n}`: {d.get('reason') or ''}"
                elif v == "vacuous":
                    why = f"The proof for `{n}` was vacuous: {d.get('reason') or ''}"
                else:
                    why = f"Kani error on `{n}`: {(d.get('reason') or '')[:400]}"
                failed_checks = "\n".join(
                    f"- {k['property']}" + (f" ({(k.get('file') or '').split('/')[-1]}:{k['line']})" if k.get("line") else "")
                    for k in d.get("checks", [])
                    if k.get("status") == "FAILURE"
                )
                fb = "\n".join(x for x in (d.get("reason"), failed_checks) if x)
                return self._record(
                    attempt, proposal, "retry", why, failedStage="kani", counterexample=c, feedback=fb,
                    edgeCaseGap=edge_case_gap(c, proposal["edge_cases_considered"]) if c else None,
                )

        self._call(["promote", "--ws", str(self.ws)])
        self.best_code = proposal["code"]
        self.best_bench = bench["perFn"]
        self.best_attempt = attempt
        for r in bench["perFn"]:
            self.best_ns[r["fn"]] = r["candNs"]
            self.ref_ns[r["fn"]] = r["refNs"]
            if r.get("changed") is not False:
                self.changed_fns.add(r["fn"])
        for i, e in enumerate(self.entries):
            self.proof_ms[e["name"]] = self.proof_ms.get(e["name"], 0) + (proofs[i].get("solveMs", 0) if i < len(proofs) else 0)
        faster = re.sub(r"^faster: ", "", bench["reason"])
        if not self.tested_only:
            return self._record(attempt, proposal, "accept", f"Proved equivalent for every input within the bounds, and faster ({faster}).")
        proved = [f"`{e['name']}`" for e in self.entries if e["name"] not in self.tested_only]
        tested = [f"`{f}`" for f in tested_only_changed]
        parts = [p for p in (
            f"proved equivalent within the bounds: {', '.join(proved)}" if proved else "",
            f"changed but property-tested only (no proof): {', '.join(tested)}" if tested else "",
        ) if p]
        return self._record(attempt, proposal, "accept", f"Accepted and faster ({faster}). Evidence: {'; '.join(parts)}.")
