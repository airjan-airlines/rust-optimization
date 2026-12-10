// One optimization run (SPEC section 4): contract check -> workspace -> reference sanity
// proofs -> attempts (LLM, guard, compile, proptest, bench, kani) -> summary.
import fs from "node:fs";
import path from "node:path";
import { createTwoFilesPatch } from "diff";
import type {
  AttemptRecord,
  BenchDetail,
  BenchFn,
  Counterexample,
  Decision,
  EntrySpec,
  Event,
  KaniDetail,
  Proposal,
  RunOptions,
  RunSummary,
  Stage,
  VerusDetail,
  Versions,
  Violation,
} from "../../shared/events.ts";
import type { Proposer, ProposeContext, VerusContext } from "./proposers/types.ts";
import { CORPUS, WORK } from "./paths.ts";
import { Aborted, vlab } from "./vlab.ts";
import { isFatalApiError } from "./apierr.ts";
import { edgeCaseGap } from "./edgecases.ts";

export const DEFAULT_OPTIONS: RunOptions = {
  maxAttempts: 6,
  plateau: 3,
  minGainPct: 5,
  maxRegressPct: 5,
  kaniTimeoutSec: 600,
  proptestCases: 10_000,
  proposer: "openai",
  style: "default",
  prover: "verus",
  proofRepairs: 6,
  liftAttempts: 8,
  verusRlimit: 30,
  verusTimeoutSec: 300,
};

type Emit = (e: Event) => void;

/** Strip the header vlab adds to installed modules. */
const unheader = (s: string) => s.replace(/^use vstd::prelude::\*; use crate::types::\*; (use crate::vref::\*; )?/, "").replace(/^use crate::types::\*; /, "");

export class Run {
  readonly id: string;
  readonly ws: string;
  private readonly target: string;
  private ctl = new AbortController();
  private emit: Emit;
  private stopReason: string | null = null;
  private fatal: string | null = null;

  constructor(
    id: string,
    private source: string,
    private opts: RunOptions,
    private proposer: Proposer,
    private versions: Versions,
    emit: Emit,
    private corpusId?: string,
  ) {
    this.id = id;
    this.ws = path.join(WORK, id);
    this.target = path.join(this.ws, "target");
    this.emit = (e) => emit({ ...e, ts: Date.now() });
  }

  stop(reason = "stopped by user") {
    this.stopReason = reason;
    this.ctl.abort();
  }

  private get signal() {
    return this.ctl.signal;
  }

  /** Run one vlab stage with stage_started / stage_log events around it. */
  private stageCall<T>(attempt: number, stage: Stage, args: string[], fn?: string, timeoutMs?: number): Promise<T> {
    return vlab<T>(args, {
      signal: this.signal,
      timeoutMs,
      targetDir: this.target,
      onLog: (line) => this.emit({ t: "stage_log", attempt, stage, fn, line }),
    });
  }

  async start(): Promise<RunSummary> {
    const t0 = Date.now();
    const o = this.opts;
    this.emit({ t: "run_started", runId: this.id, source: this.source, corpusId: this.corpusId, options: o, versions: this.versions });
    const finish = (s: Omit<RunSummary, "durationMs">): RunSummary => {
      const summary = { ...s, durationMs: Date.now() - t0 };
      fs.rmSync(this.target, { recursive: true, force: true });
      this.emit({ t: "run_finished", summary });
      return summary;
    };
    try {
      return await this.main(finish);
    } catch (e) {
      if (e instanceof Aborted || this.signal.aborted) {
        return finish({ outcome: "stopped", reason: this.stopReason ?? "stopped", attempts: this.attemptCount, accepted: this.accepted, counterexamplesCaught: this.cexCaught, perFn: this.summaryFns(), bestCode: this.bestCode });
      }
      return finish({ outcome: "error", reason: String((e as Error).message ?? e), attempts: this.attemptCount, accepted: this.accepted, counterexamplesCaught: this.cexCaught, perFn: this.summaryFns(), bestCode: this.bestCode });
    }
  }

  // ---- run state
  private entries: EntrySpec[] = [];
  private attemptCount = 0;
  private accepted = 0;
  private cexCaught = 0;
  private refNs = new Map<string, number>();
  private bestNs = new Map<string, number>();
  private proofMs = new Map<string, number>();
  /** Functions an accepted attempt actually changed (unchanged ones keep speedup 1). */
  private changedFns = new Set<string>();
  /** Functions whose reference sanity proof was out of reach: no Kani, property tests only. */
  private testedOnly = new Set<string>();
  private bestCode = "";
  private bestBench: BenchFn[] | null = null;
  private bestAttempt: number | null = null;
  private history: AttemptRecord[] = [];
  private llmCalls = 0;
  private verus: VerusContext | null = null;

  private summaryFns() {
    return this.entries.map((e) => {
      // Reference and final timings come from the same benchmark binary (the last accepted
      // attempt), so build-to-build layout noise does not show up as a fake speedup.
      const r = this.refNs.get(e.name) ?? null;
      const changed = this.changedFns.has(e.name);
      const f = changed ? this.bestNs.get(e.name) ?? r : r;
      const evidence = !changed ? "unchanged" : this.testedOnly.has(e.name) ? "tested_only" : "proved";
      return { fn: e.name, refNs: r, finalNs: f, speedup: r && f ? r / f : null, proofMs: this.proofMs.get(e.name) ?? 0, changed, evidence } as const;
    });
  }

  private async main(finish: (s: Omit<RunSummary, "durationMs">) => RunSummary): Promise<RunSummary> {
    const o = this.opts;
    fs.mkdirSync(this.ws, { recursive: true });
    const pastePath = path.join(this.ws, "..", `${this.id}.paste.rs`);
    fs.writeFileSync(pastePath, this.source);

    // ---- setup 1: contract check + workspace generation (vlab gen does both)
    const prover = o.prover ?? "verus";
    const gen = await vlab<any>(["gen", "--paste", pastePath, "--out", this.ws, "--prover", prover], { signal: this.signal, targetDir: this.target });
    this.emit({ t: "contract_result", ok: gen.ok, entries: gen.entries ?? [], violations: gen.violations ?? [] });
    if (!gen.ok) {
      return finish({ outcome: "contract_failed", reason: `${gen.violations.length} contract violation(s)`, attempts: 0, accepted: 0, counterexamplesCaught: 0, perFn: [] });
    }
    this.entries = gen.entries;
    this.emit({ t: "workspace_result", ok: true });
    const analysis = JSON.parse(fs.readFileSync(path.join(this.ws, "vlab.json"), "utf8"));
    const reference = this.source;
    this.bestCode = reference;

    if (prover === "verus") {
      const why = await this.setupVerus(analysis.typesRs);
      if (why) return finish({ outcome: "setup_failed", reason: why, attempts: 0, accepted: 0, counterexamplesCaught: 0, perFn: [], llmCalls: this.llmCalls, prover });
      return this.loop(finish, reference, analysis.typesRs);
    }

    // ---- setup 2: reference sanity proofs (panic-free, loop-bounded)
    this.emit({ t: "setup_started", fns: this.entries.map((e) => e.name) });
    const refSanity: (KaniDetail & { fn: string })[] = [];
    // A sanity proof that only runs out of time or memory says nothing bad about the reference,
    // just that Kani cannot handle it at these bounds: that function is then accepted on
    // property-test evidence alone ("tested only"). A real counterexample, a vacuous proof or a
    // Kani error still stops the run.
    const outOfReach = (d: KaniDetail) => d.verdict === "timeout";
    for (const e of this.entries) {
      const d = await this.stageCall<KaniDetail>(0, "kani", ["verify", "--ws", this.ws, "--fn", e.name, "--sanity", "--timeout", String(o.kaniTimeoutSec)], e.name);
      refSanity.push({ ...d, kind: "kani", fn: e.name });
      if (outOfReach(d)) this.testedOnly.add(e.name);
      else if (d.verdict !== "proved") break;
    }
    const setupOk = refSanity.length === this.entries.length && refSanity.every((d) => d.verdict === "proved" || outOfReach(d));
    this.emit({ t: "setup_result", ok: setupOk, refSanity });
    if (!setupOk) {
      const bad = refSanity.find((d) => d.verdict !== "proved" && !outOfReach(d))!;
      return finish({ outcome: "setup_failed", reason: `the reference itself fails Kani for \`${bad.fn}\`: ${bad.verdict}${bad.counterexample ? ` (${bad.counterexample.failedProperty})` : bad.reason ? ` (${bad.reason})` : ""}`, attempts: 0, accepted: 0, counterexamplesCaught: 0, perFn: [] });
    }

    return this.loop(finish, reference, analysis.typesRs);
  }

  private async loop(finish: (s: Omit<RunSummary, "durationMs">) => RunSummary, reference: string, typesRs: string): Promise<RunSummary> {
    const o = this.opts;
    // ---- attempts
    let sinceAccept = 0;
    let stopWhy = `reached the attempt budget (${o.maxAttempts})`;
    for (let attempt = 1; attempt <= o.maxAttempts; attempt++) {
      this.attemptCount = attempt;
      const rec = this.verus ? await this.attemptVerus(attempt, reference, typesRs) : await this.attempt(attempt, reference, typesRs);
      this.history.push(rec);
      if (rec.verdict === "accept") {
        this.accepted++;
        sinceAccept = 0;
      } else {
        sinceAccept++;
      }
      if (this.fatal) {
        stopWhy = this.fatal;
        break;
      }
      if (o.plateau > 0 && this.accepted > 0 && sinceAccept >= o.plateau) {
        stopWhy = `plateau: ${sinceAccept} attempts in a row without improving on the best version`;
        this.emit({ t: "decision", attempt, action: "give_up", reason: `Stopping early: ${stopWhy}.` });
        break;
      }
    }
    const last = this.history[this.history.length - 1];
    if (stopWhy.startsWith("reached") && last && last.verdict !== "accept") {
      this.emit({ t: "decision", attempt: this.attemptCount, action: "give_up", reason: `Stopping: ${stopWhy}.` });
    }
    return finish({
      outcome: this.accepted > 0 ? "improved" : "no_improvement",
      reason: stopWhy,
      attempts: this.attemptCount,
      accepted: this.accepted,
      counterexamplesCaught: this.cexCaught,
      perFn: this.summaryFns(),
      bestCode: this.bestCode,
      llmCalls: this.llmCalls,
      prover: this.verus ? "verus" : "kani",
    });
  }

  // ---------------------------------------------------------------- Verus mode

  /** Install the lifted reference (corpus file or LLM lifting) and prove it. Returns a failure reason. */
  private async setupVerus(typesRs: string): Promise<string | null> {
    const o = this.opts;
    this.emit({ t: "setup_started", fns: this.entries.map((e) => e.name) });
    const corpusVref = this.corpusId ? path.join(CORPUS, this.corpusId, "verus", "vref.rs") : null;
    const tryInstall = async (code: string, round: number): Promise<{ ok: boolean; violations?: Violation[]; detail?: VerusDetail; info?: any }> => {
      const file = path.join(this.ws, `vref_${round}.rs`);
      fs.writeFileSync(file, code);
      this.emit({ t: "stage_started", attempt: 0, stage: "guard", fn: "vref" });
      let ts = Date.now();
      const r = await this.stageCall<any>(0, "guard", ["vref", "--ws", this.ws, "--file", file], "vref");
      this.emit({ t: "stage_result", attempt: 0, stage: "guard", fn: "vref", ok: r.ok, ms: Date.now() - ts, detail: { kind: "guard", violations: r.violations ?? [] } });
      if (!r.ok) return { ok: false, violations: r.violations };
      this.emit({ t: "stage_started", attempt: 0, stage: "verus", fn: "vref" });
      ts = Date.now();
      const d = await this.stageCall<VerusDetail>(0, "verus", ["verus", "--ws", this.ws, "--module", "vref", "--timeout", String(o.verusTimeoutSec ?? 300), "--rlimit", String(o.verusRlimit ?? 30)], "vref");
      const detail: VerusDetail = { ...d, kind: "verus", round };
      this.emit({ t: "stage_result", attempt: 0, stage: "verus", fn: "vref", ok: d.verdict === "proved", ms: Date.now() - ts, detail });
      return { ok: d.verdict === "proved", detail, info: r.verus };
    };

    let lifted: "corpus" | "llm" | "none" = "none";
    let rounds = 0;
    let info: any = null;
    let last: VerusDetail | undefined;
    let vrefCode = "";
    if (corpusVref && fs.existsSync(corpusVref)) {
      vrefCode = fs.readFileSync(corpusVref, "utf8");
      const r = await tryInstall(vrefCode, 0);
      last = r.detail;
      if (!r.ok) {
        const why = r.violations?.length ? r.violations.map((v) => v.msg).join("; ") : `Verus: ${r.detail?.verdict} (${r.detail?.failedFns.join(", ")})`;
        this.emit({ t: "setup_result", ok: false, refSanity: [], verus: { proved: [], testedOnly: [], lifted: "corpus", liftRounds: 0, detail: last } });
        return `the corpus lifted reference does not verify: ${why.slice(0, 600)}`;
      }
      info = r.info;
      lifted = "corpus";
    } else if (this.proposer.lift) {
      const max = o.liftAttempts ?? 8;
      let previous: { code: string; violations?: Violation[]; detail?: VerusDetail | null } | undefined;
      for (let round = 1; round <= max; round++) {
        rounds = round;
        this.emit({ t: "stage_started", attempt: 0, stage: "lift" });
        const tl = Date.now();
        let p: Proposal;
        try {
          this.llmCalls++;
          p = await this.proposer.lift({
            reference: this.source,
            entries: this.entries,
            frozenTypes: typesRs,
            round,
            maxRounds: max,
            previous,
            signal: this.signal,
            onThinking: (text) => this.emit({ t: "llm_thinking_delta", attempt: 0, text }),
          });
        } catch (e) {
          if (this.signal.aborted) throw new Aborted();
          this.emit({ t: "stage_result", attempt: 0, stage: "lift", ok: false, ms: Date.now() - tl, detail: { kind: "llm", error: String((e as Error).message ?? e), model: this.proposer.model } });
          if (isFatalApiError(e)) return `the model API refused the request (${(e as Error).message})`;
          continue;
        }
        this.emit({ t: "stage_result", attempt: 0, stage: "lift", ok: true, ms: Date.now() - tl, detail: { kind: "llm", model: this.proposer.model } });
        const r = await this.tryCode(tryInstall, p.code, round);
        last = r.detail;
        if (r.ok) {
          info = r.info;
          vrefCode = p.code;
          lifted = "llm";
          break;
        }
        previous = { code: p.code, violations: r.violations, detail: r.detail };
      }
    }
    if (!info) {
      // No verified lifted reference: every entry is checked by tests only.
      this.verus = { vref: this.source, proved: [], testedOnly: this.entries.map((e) => e.name), specs: {} };
    } else {
      this.verus = { vref: vrefCode, proved: info.proved, testedOnly: info.testedOnly, specs: info.specs };
      this.bestCode = vrefCode;
    }
    for (const f of this.verus.testedOnly) this.testedOnly.add(f);
    this.emit({ t: "setup_result", ok: true, refSanity: [], verus: { proved: this.verus.proved, testedOnly: this.verus.testedOnly, lifted, liftRounds: rounds, detail: last } });
    return null;
  }

  private tryCode<T>(f: (code: string, round: number) => Promise<T>, code: string, round: number): Promise<T> {
    return f(code, round);
  }

  /** One Verus attempt: propose, then guard, compile, tests, bench, Verus; failed proofs get repair rounds. */
  private async attemptVerus(attempt: number, reference: string, typesRs: string): Promise<AttemptRecord> {
    const o = this.opts;
    const maxRounds = this.proposer.canRepair ? o.proofRepairs ?? 6 : 0;
    this.emit({ t: "attempt_started", attempt });
    let proposal: Proposal | null = null;
    const decide = (action: Decision, reason: string, extra: Partial<AttemptRecord> & { edgeCaseGap?: string } = {}): AttemptRecord => {
      this.emit({ t: "decision", attempt, action, reason, failedStage: extra.failedStage, edgeCaseGap: extra.edgeCaseGap });
      return { attempt, strategy: proposal?.strategy ?? "", edgeCases: proposal?.edge_cases_considered ?? [], verdict: action, reason, failedStage: extra.failedStage, counterexample: extra.counterexample, feedback: extra.feedback, code: proposal?.code ?? "" };
    };
    let repair = undefined as ProposeContext["repair"];
    let benchPassed: any = null;
    for (let round = 0; round <= maxRounds; round++) {
      // 1. LLM (a fresh proposal, or a proof repair)
      this.emit({ t: "stage_started", attempt, stage: "llm" });
      const tl = Date.now();
      try {
        this.llmCalls++;
        proposal = await this.proposer.propose({
          attempt,
          reference,
          entries: this.entries,
          frozenTypes: typesRs,
          best: { code: this.bestCode, bench: this.bestBench, attempt: this.bestAttempt },
          history: this.history,
          signal: this.signal,
          onThinking: (text) => this.emit({ t: "llm_thinking_delta", attempt, text }),
          prover: "verus",
          verus: this.verus!,
          repair,
        });
      } catch (e) {
        if (this.signal.aborted) throw new Aborted();
        this.emit({ t: "stage_result", attempt, stage: "llm", ok: false, ms: Date.now() - tl, detail: { kind: "llm", error: String((e as Error).message ?? e), model: this.proposer.model } });
        if (isFatalApiError(e)) {
          this.fatal = `the model API refused the request (${(e as Error).message})`;
          return decide("give_up", `Stopping: ${this.fatal}`, { failedStage: "llm" });
        }
        return decide("retry", `The model did not return a valid proposal: ${(e as Error).message}`, { failedStage: "llm" });
      }
      this.emit({ t: "stage_result", attempt, stage: "llm", ok: true, ms: Date.now() - tl, detail: { kind: "llm", model: this.proposer.model, usage: (this.proposer as any).usage ? { ...(this.proposer as any).usage } : undefined } });
      const prev = repair?.code ?? (this.history.length ? this.history[this.history.length - 1].code || this.bestCode : this.bestCode);
      this.emit({ t: "llm_proposal", attempt, proposal, round, diff: createTwoFilesPatch("reference.rs", "candidate.rs", reference, proposal.code), diffVsPrev: createTwoFilesPatch("previous.rs", "candidate.rs", prev, proposal.code), prevCode: prev });
      const canRepair = round < maxRounds;
      const fixRound = (r: Omit<NonNullable<ProposeContext["repair"]>, "round" | "maxRounds">) => {
        repair = { ...r, round: round + 1, maxRounds };
      };

      // 2. guardrails
      const candPath = path.join(this.ws, `attempt_${attempt}${round ? `_r${round}` : ""}.rs`);
      fs.writeFileSync(candPath, proposal.code);
      this.emit({ t: "stage_started", attempt, stage: "guard" });
      let ts = Date.now();
      const g = await this.stageCall<any>(attempt, "guard", ["guard", "--ws", this.ws, "--candidate", candPath]);
      this.emit({ t: "stage_result", attempt, stage: "guard", ok: g.ok, ms: Date.now() - ts, detail: { kind: "guard", violations: g.violations } });
      if (!g.ok) {
        const all = g.violations.map((x: any) => `- line ${x.line} [${x.rule}]: ${x.msg}`).join("\n");
        if (round > 0 && canRepair) {
          fixRound({ code: proposal.code, detail: null, violations: g.violations });
          continue;
        }
        const v = g.violations.slice(0, 5).map((x: any) => `line ${x.line}: [${x.rule}] ${x.msg}`).join("; ");
        return decide("retry", `Rejected by guardrails: ${v}`, { failedStage: "guard", feedback: all });
      }

      // 3. compile
      this.emit({ t: "stage_started", attempt, stage: "compile" });
      ts = Date.now();
      const b = await this.stageCall<any>(attempt, "compile", ["build", "--ws", this.ws]);
      this.emit({ t: "stage_result", attempt, stage: "compile", ok: b.ok, ms: Date.now() - ts, detail: { kind: "compile", errors: b.errors } });
      if (!b.ok) {
        const rendered = (b.errors as any[]).map((x) => x.rendered || x.msg).join("\n").slice(0, 6000);
        if (round > 0 && canRepair) {
          fixRound({ code: proposal.code, detail: null, compile: rendered });
          continue;
        }
        const first = b.errors[0];
        return decide("retry", `Compile error${first?.line ? ` at line ${first.line}` : ""}: ${first?.msg ?? "unknown"}`, { failedStage: "compile", feedback: rendered });
      }

      // 4. differential tests
      for (const e of this.entries) this.emit({ t: "stage_started", attempt, stage: "proptest", fn: e.name });
      ts = Date.now();
      const pt = await this.stageCall<any>(attempt, "proptest", ["test", "--ws", this.ws, "--cases", String(o.proptestCases)]);
      let ptFail: { fn: string; cex?: Counterexample; why: string } | null = null;
      for (const e of this.entries) {
        const r = (pt.perFn as any[]).find((x) => x.fn === e.name);
        const ok = !!r?.ok;
        this.emit({ t: "stage_result", attempt, stage: "proptest", fn: e.name, ok, ms: r?.ms ?? Date.now() - ts, detail: { kind: "proptest", cases: r?.cases ?? o.proptestCases, counterexample: r?.counterexample, abort: r?.abort, error: r ? undefined : pt.error ?? "no result" } });
        if (!ok && !ptFail) ptFail = { fn: e.name, cex: r?.counterexample, why: r?.abort ?? pt.error ?? "outputs differ" };
      }
      if (ptFail) {
        if (ptFail.cex) this.cexCaught++;
        const c = ptFail.cex;
        const reason = c ? `Tests found an input where \`${ptFail.fn}\` differs: ${c.input} → expected ${c.expected}, got ${c.got}.` : `Tests failed for \`${ptFail.fn}\`: ${ptFail.why}`;
        return decide("retry", reason, { failedStage: "proptest", counterexample: c, edgeCaseGap: c ? edgeCaseGap(c, proposal.edge_cases_considered) : undefined });
      }

      // 5. benchmark vs current best
      for (const e of this.entries) this.emit({ t: "stage_started", attempt, stage: "bench", fn: e.name });
      ts = Date.now();
      const bench = await this.stageCall<any>(attempt, "bench", ["bench", "--ws", this.ws, "--min-gain", String(o.minGainPct), "--max-regress", String(o.maxRegressPct)]);
      const bms = Date.now() - ts;
      for (const e of this.entries) {
        const r = (bench.perFn as any[]).find((x) => x.fn === e.name);
        if (r?.refNs && !this.refNs.has(e.name)) this.refNs.set(e.name, r.refNs);
        const fnOk = !!r?.ok && (r.changed === false || (r.gainPct ?? 0) >= -o.maxRegressPct);
        this.emit({ t: "stage_result", attempt, stage: "bench", fn: e.name, ok: fnOk, ms: bms, detail: { kind: "bench", perFn: r ? [r] : [], faster: bench.faster, reason: bench.reason } });
      }
      if (!bench.faster) {
        // A repair round that changed the code into something slower: judge it like a new attempt.
        const table = (bench.perFn as any[]).map((x) => `- ${x.fn}: best ${x.bestNs?.toFixed(3)} ns, yours ${x.candNs?.toFixed(3)} ns (${x.changed === false ? "unchanged" : `${x.gainPct > 0 ? "+" : ""}${x.gainPct}%`})`).join("\n");
        return decide("reject_slower", `Not faster than the current best: ${bench.reason}.`, { failedStage: "bench", feedback: table });
      }
      benchPassed = bench;

      // 6. Verus: the whole candidate module
      this.emit({ t: "stage_started", attempt, stage: "verus" });
      ts = Date.now();
      const d = await this.stageCall<VerusDetail>(attempt, "verus", ["verus", "--ws", this.ws, "--module", "candidate", "--timeout", String(o.verusTimeoutSec ?? 300), "--rlimit", String(o.verusRlimit ?? 30)]);
      const detail: VerusDetail = { ...d, kind: "verus", round };
      this.emit({ t: "stage_result", attempt, stage: "verus", ok: d.verdict === "proved", ms: Date.now() - ts, detail });
      if (d.verdict !== "proved") {
        if (canRepair) {
          fixRound({ code: proposal.code, detail });
          continue;
        }
        const msgs = d.messages.map((m) => m.text).join("\n\n").slice(0, 6000) || (d.raw ?? "").slice(-3000);
        return decide("retry", `Verus could not prove the candidate (${d.verdict}${d.failedFns.length ? `: ${d.failedFns.join(", ")}` : ""}) after ${round} repair round(s).`, { failedStage: "verus", feedback: msgs });
      }

      // Accept: verified, tested and faster.
      await vlab(["promote", "--ws", this.ws], { signal: this.signal, targetDir: this.target });
      this.bestCode = proposal.code;
      this.bestBench = benchPassed.perFn;
      this.bestAttempt = attempt;
      const changed: string[] = [];
      for (const r of benchPassed.perFn as BenchFn[]) {
        this.bestNs.set(r.fn, r.candNs);
        this.refNs.set(r.fn, r.refNs);
        if (r.changed !== false) {
          this.changedFns.add(r.fn);
          changed.push(r.fn);
        }
      }
      for (const e of this.entries) if (changed.includes(e.name) && !this.testedOnly.has(e.name)) this.proofMs.set(e.name, (this.proofMs.get(e.name) ?? 0) + d.wallMs);
      const faster = benchPassed.reason.replace(/^faster: /, "");
      const proved = changed.filter((f) => !this.testedOnly.has(f)).map((f) => `\`${f}\``);
      const tested = changed.filter((f) => this.testedOnly.has(f)).map((f) => `\`${f}\``);
      const parts = [proved.length ? `verified equal to the original for every input (Verus): ${proved.join(", ")}` : "", tested.length ? `tested only (no spec in the reference): ${tested.join(", ")}` : ""].filter(Boolean);
      return decide("accept", `Accepted and faster (${faster})${round ? ` after ${round} proof repair round(s)` : ""}. ${parts.join("; ")}.`);
    }
    return decide("retry", "Out of proof-repair rounds.", { failedStage: "verus" });
  }

  private async attempt(attempt: number, reference: string, typesRs: string): Promise<AttemptRecord> {
    const o = this.opts;
    this.emit({ t: "attempt_started", attempt });
    const decide = (action: Decision, reason: string, extra: Partial<AttemptRecord> & { edgeCaseGap?: string } = {}): AttemptRecord => {
      this.emit({ t: "decision", attempt, action, reason, failedStage: extra.failedStage, edgeCaseGap: extra.edgeCaseGap });
      return { attempt, strategy: proposal?.strategy ?? "", edgeCases: proposal?.edge_cases_considered ?? [], verdict: action, reason, failedStage: extra.failedStage, counterexample: extra.counterexample, feedback: extra.feedback, code: proposal?.code ?? "" };
    };
    let proposal: Awaited<ReturnType<Proposer["propose"]>> | null = null;

    // 1. LLM
    this.emit({ t: "stage_started", attempt, stage: "llm" });
    const tl = Date.now();
    try {
      proposal = await this.proposer.propose({
        attempt,
        reference,
        entries: this.entries,
        frozenTypes: typesRs,
        best: { code: this.bestCode, bench: this.bestBench, attempt: this.bestAttempt },
        history: this.history,
        signal: this.signal,
        onThinking: (text) => this.emit({ t: "llm_thinking_delta", attempt, text }),
      });
    } catch (e) {
      if (this.signal.aborted) throw new Aborted();
      this.emit({ t: "stage_result", attempt, stage: "llm", ok: false, ms: Date.now() - tl, detail: { kind: "llm", error: String((e as Error).message ?? e), model: this.proposer.model } });
      if (isFatalApiError(e)) {
        // Retrying cannot help (no credits, bad key): stop the run, keep what was accepted.
        this.fatal = `the model API refused the request (${(e as Error).message})`;
        return decide("give_up", `Stopping: ${this.fatal}`, { failedStage: "llm" });
      }
      return decide("retry", `The model did not return a valid proposal: ${(e as Error).message}`, { failedStage: "llm" });
    }
    this.emit({ t: "stage_result", attempt, stage: "llm", ok: true, ms: Date.now() - tl, detail: { kind: "llm", model: this.proposer.model, usage: (this.proposer as any).usage ? { ...(this.proposer as any).usage } : undefined } });
    const prev = this.history.length ? this.history[this.history.length - 1].code || this.bestCode : reference;
    this.emit({
      t: "llm_proposal",
      attempt,
      proposal,
      diff: createTwoFilesPatch("reference.rs", "candidate.rs", reference, proposal.code),
      diffVsPrev: createTwoFilesPatch("previous.rs", "candidate.rs", prev, proposal.code),
      prevCode: prev,
    });

    // 2. guardrails
    const candPath = path.join(this.ws, `attempt_${attempt}.rs`);
    fs.writeFileSync(candPath, proposal.code);
    this.emit({ t: "stage_started", attempt, stage: "guard" });
    let ts = Date.now();
    const g = await this.stageCall<any>(attempt, "guard", ["guard", "--ws", this.ws, "--candidate", candPath]);
    this.emit({ t: "stage_result", attempt, stage: "guard", ok: g.ok, ms: Date.now() - ts, detail: { kind: "guard", violations: g.violations } });
    if (!g.ok) {
      const v = g.violations.slice(0, 5).map((x: any) => `line ${x.line}: [${x.rule}] ${x.msg}`).join("; ");
      const all = g.violations.map((x: any) => `- line ${x.line} [${x.rule}]: ${x.msg}`).join("\n");
      return decide("retry", `Rejected by guardrails: ${v}`, { failedStage: "guard", feedback: all });
    }

    // 3. compile
    this.emit({ t: "stage_started", attempt, stage: "compile" });
    ts = Date.now();
    const b = await this.stageCall<any>(attempt, "compile", ["build", "--ws", this.ws]);
    this.emit({ t: "stage_result", attempt, stage: "compile", ok: b.ok, ms: Date.now() - ts, detail: { kind: "compile", errors: b.errors } });
    if (!b.ok) {
      const first = b.errors[0];
      const rendered = (b.errors as any[]).map((x) => x.rendered || x.msg).join("\n").slice(0, 4000);
      return decide("retry", `Compile error${first?.line ? ` at line ${first.line}` : ""}: ${first?.msg ?? "unknown"}`, { failedStage: "compile", feedback: rendered });
    }

    // 4. property tests (one run covers every pub fn; one result per fn)
    for (const e of this.entries) this.emit({ t: "stage_started", attempt, stage: "proptest", fn: e.name });
    ts = Date.now();
    const pt = await this.stageCall<any>(attempt, "proptest", ["test", "--ws", this.ws, "--cases", String(o.proptestCases)]);
    const ms = Date.now() - ts;
    let ptFail: { fn: string; cex?: Counterexample; why: string } | null = null;
    for (const e of this.entries) {
      const r = (pt.perFn as any[]).find((x) => x.fn === e.name);
      const ok = !!r?.ok;
      this.emit({ t: "stage_result", attempt, stage: "proptest", fn: e.name, ok, ms: r?.ms ?? ms, detail: { kind: "proptest", cases: r?.cases ?? o.proptestCases, counterexample: r?.counterexample, abort: r?.abort, error: r ? undefined : pt.error ?? "no result" } });
      if (!ok && !ptFail) ptFail = { fn: e.name, cex: r?.counterexample, why: r?.abort ?? pt.error ?? "outputs differ" };
    }
    if (ptFail) {
      if (ptFail.cex) this.cexCaught++;
      const c = ptFail.cex;
      const reason = c
        ? `Property tests found an input where \`${ptFail.fn}\` differs: ${c.input} → expected ${c.expected}, got ${c.got}.`
        : `Property tests failed for \`${ptFail.fn}\`: ${ptFail.why}`;
      return decide("retry", reason, { failedStage: "proptest", counterexample: c, edgeCaseGap: c ? edgeCaseGap(c, proposal.edge_cases_considered) : undefined });
    }

    // 5. benchmark vs current best
    for (const e of this.entries) this.emit({ t: "stage_started", attempt, stage: "bench", fn: e.name });
    ts = Date.now();
    const bench = await this.stageCall<any>(attempt, "bench", ["bench", "--ws", this.ws, "--min-gain", String(o.minGainPct), "--max-regress", String(o.maxRegressPct)]);
    const bms = Date.now() - ts;
    const benchDetail: BenchDetail = { kind: "bench", perFn: bench.perFn, faster: bench.faster, reason: bench.reason };
    for (const e of this.entries) {
      const r = (bench.perFn as any[]).find((x) => x.fn === e.name);
      if (r?.refNs && !this.refNs.has(e.name)) this.refNs.set(e.name, r.refNs);
      const fnOk = !!r?.ok && (r.changed === false || (r.gainPct ?? 0) >= -o.maxRegressPct);
      this.emit({ t: "stage_result", attempt, stage: "bench", fn: e.name, ok: fnOk, ms: bms, detail: { ...benchDetail, perFn: r ? [r] : [] } });
    }
    if (!bench.faster) {
      const table = (bench.perFn as any[]).map((x) => `- ${x.fn}: best ${x.bestNs?.toFixed(3)} ns, yours ${x.candNs?.toFixed(3)} ns (${x.changed === false ? "unchanged" : `${x.gainPct > 0 ? "+" : ""}${x.gainPct}%`})`).join("\n");
      return decide("reject_slower", `Not faster than the current best: ${bench.reason}.`, { failedStage: "bench", feedback: table });
    }

    // 6. Kani equivalence proof, one harness per pub fn
    const proofs: KaniDetail[] = [];
    const testedOnlyChanged: string[] = [];
    for (const e of this.entries) {
      this.emit({ t: "stage_started", attempt, stage: "kani", fn: e.name });
      ts = Date.now();
      if (this.testedOnly.has(e.name)) {
        const changed = (bench.perFn as BenchFn[]).find((x) => x.fn === e.name)?.changed !== false;
        if (changed) testedOnlyChanged.push(e.name);
        const skipped: KaniDetail = {
          kind: "kani",
          harness: `equiv_${e.name}`,
          verdict: "skipped",
          checks: [],
          solver: "none",
          solveMs: 0,
          reason: changed
            ? "Kani could not finish the reference's own proof at these bounds, so this function is accepted on property tests alone"
            : "unchanged from the current best version; Kani could not finish the reference's own proof at these bounds",
        };
        this.emit({ t: "stage_result", attempt, stage: "kani", fn: e.name, ok: true, ms: 0, detail: skipped });
        proofs.push(skipped);
        continue;
      }
      const d = await this.stageCall<KaniDetail>(attempt, "kani", ["verify", "--ws", this.ws, "--fn", e.name, "--timeout", String(o.kaniTimeoutSec)], e.name);
      const detail: KaniDetail = { ...d, kind: "kani" };
      this.emit({ t: "stage_result", attempt, stage: "kani", fn: e.name, ok: d.verdict === "proved", ms: Date.now() - ts, detail });
      proofs.push(detail);
      if (d.verdict !== "proved") {
        if (d.counterexample) this.cexCaught++;
        const c = d.counterexample;
        const why =
          d.verdict === "counterexample" && c
            ? `Kani found a counterexample for \`${e.name}\` (${c.failedProperty}): ${c.input} → expected ${c.expected}, got ${c.got}.`
            : d.verdict === "timeout"
              ? `Kani timed out on \`${e.name}\`: ${d.reason ?? ""}`
              : d.verdict === "vacuous"
                ? `The proof for \`${e.name}\` was vacuous: ${d.reason ?? ""}`
                : `Kani error on \`${e.name}\`: ${(d.reason ?? "").slice(0, 400)}`;
        const failedChecks = (d.checks ?? []).filter((k) => k.status === "FAILURE").map((k) => `- ${k.property}${k.line ? ` (${k.file?.split("/").pop()}:${k.line})` : ""}`).join("\n");
        return decide("retry", why, { failedStage: "kani", counterexample: c, feedback: [d.reason, failedChecks].filter(Boolean).join("\n"), edgeCaseGap: c ? edgeCaseGap(c, proposal.edge_cases_considered) : undefined });
      }
    }

    // Accept: proved for every pub fn and faster.
    await vlab(["promote", "--ws", this.ws], { signal: this.signal, targetDir: this.target });
    this.bestCode = proposal.code;
    this.bestBench = bench.perFn;
    this.bestAttempt = attempt;
    for (const r of bench.perFn as BenchFn[]) {
      this.bestNs.set(r.fn, r.candNs);
      this.refNs.set(r.fn, r.refNs);
      if (r.changed !== false) this.changedFns.add(r.fn);
    }
    for (const [i, e] of this.entries.entries()) this.proofMs.set(e.name, (this.proofMs.get(e.name) ?? 0) + (proofs[i]?.solveMs ?? 0));
    const faster = bench.reason.replace(/^faster: /, "");
    if (this.testedOnly.size === 0) {
      return decide("accept", `Proved equivalent for every input within the bounds, and faster (${faster}).`);
    }
    const proved = this.entries.filter((e) => !this.testedOnly.has(e.name)).map((e) => `\`${e.name}\``);
    const tested = testedOnlyChanged.map((f) => `\`${f}\``);
    const parts = [
      proved.length ? `proved equivalent within the bounds: ${proved.join(", ")}` : "",
      tested.length ? `changed but property-tested only (no proof): ${tested.join(", ")}` : "",
    ].filter(Boolean);
    return decide("accept", `Accepted and faster (${faster}). Evidence: ${parts.join("; ")}.`);
  }
}

export { unheader };
