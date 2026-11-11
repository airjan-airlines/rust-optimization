// Folds the event stream into view state. The UI is a pure function of this state.
import type {
  BenchFn,
  Decision,
  EntrySpec,
  Event,
  KaniDetail,
  Proposal,
  RunOptions,
  RunSummary,
  Stage,
  StageDetail,
  Versions,
  Violation,
} from "../../../shared/events.ts";

export type StepStatus = "pending" | "running" | "ok" | "fail" | "skipped";

export type Step = {
  stage: Stage;
  fn?: string;
  status: StepStatus;
  ms?: number;
  detail?: StageDetail;
  startedAt?: number;
};

export type AttemptState = {
  n: number;
  startedAt?: number;
  thinking: string;
  proposal?: Proposal;
  diff?: string;
  prevCode?: string;
  steps: Record<string, Step>; // key: stage or stage:fn
  decision?: { action: Decision; reason: string; failedStage?: Stage; edgeCaseGap?: string };
  giveUp?: string;
};

export type RunState = {
  runId?: string;
  source: string;
  corpusId?: string;
  options?: RunOptions;
  versions?: Versions;
  startedAt?: number;
  contract?: { ok: boolean; entries: EntrySpec[]; violations: Violation[] };
  workspace?: { ok: boolean; error?: string };
  setup?: { status: StepStatus; refSanity: (KaniDetail & { fn: string })[]; running?: string };
  attempts: AttemptState[];
  summary?: RunSummary;
  /** Latest accepted bench numbers per fn. */
  best: Record<string, { speedup: number; attempt: number }>;
  logs: Record<string, string[]>; // key: attempt|stage|fn
  lastTs?: number;
};

export const initialRun = (): RunState => ({ source: "", attempts: [], best: {}, logs: {} });

export const stepKey = (stage: Stage, fn?: string) => (fn ? `${stage}:${fn}` : stage);
export const logKey = (attempt: number, stage: Stage, fn?: string) => `${attempt}|${stage}|${fn ?? ""}`;
const MAX_LOG = 3000;

function attempt(s: RunState, n: number): AttemptState {
  let a = s.attempts.find((x) => x.n === n);
  if (!a) {
    a = { n, thinking: "", steps: {} };
    s.attempts = [...s.attempts, a];
  }
  return a;
}

function apply(s: RunState, e: Event) {
  s.lastTs = e.ts ?? s.lastTs;
  switch (e.t) {
    case "run_started":
      s.runId = e.runId;
      s.source = e.source;
      s.corpusId = e.corpusId;
      s.options = e.options;
      s.versions = e.versions;
      s.startedAt = e.ts;
      break;
    case "contract_result":
      s.contract = { ok: e.ok, entries: e.entries, violations: e.violations };
      break;
    case "workspace_result":
      s.workspace = { ok: e.ok, error: e.error };
      break;
    case "setup_started":
      s.setup = { status: "running", refSanity: [] };
      break;
    case "setup_result":
      s.setup = { status: e.ok ? "ok" : "fail", refSanity: e.refSanity };
      break;
    case "attempt_started": {
      const a = attempt(s, e.attempt);
      a.startedAt = e.ts;
      break;
    }
    case "llm_thinking_delta": {
      const a = attempt(s, e.attempt);
      a.thinking += e.text;
      break;
    }
    case "llm_proposal": {
      const a = attempt(s, e.attempt);
      a.proposal = e.proposal;
      a.diff = e.diff;
      a.prevCode = e.prevCode;
      break;
    }
    case "stage_started": {
      if (e.attempt === 0) {
        if (s.setup) s.setup = { ...s.setup, running: e.fn };
        break;
      }
      const a = attempt(s, e.attempt);
      a.steps = { ...a.steps, [stepKey(e.stage, e.fn)]: { stage: e.stage, fn: e.fn, status: "running", startedAt: e.ts } };
      break;
    }
    case "stage_result": {
      if (e.attempt === 0) break;
      const a = attempt(s, e.attempt);
      const k = stepKey(e.stage, e.fn);
      a.steps = { ...a.steps, [k]: { ...a.steps[k], stage: e.stage, fn: e.fn, status: e.ok ? "ok" : "fail", ms: e.ms, detail: e.detail } };
      break;
    }
    case "stage_log": {
      const k = logKey(e.attempt, e.stage, e.fn);
      const arr = s.logs[k] ?? (s.logs[k] = []);
      arr.push(e.line);
      if (arr.length > MAX_LOG) arr.splice(0, arr.length - MAX_LOG);
      break;
    }
    case "decision": {
      const a = attempt(s, e.attempt);
      if (e.action === "give_up") {
        a.giveUp = e.reason;
        break;
      }
      a.decision = { action: e.action, reason: e.reason, failedStage: e.failedStage, edgeCaseGap: e.edgeCaseGap };
      // Steps that never ran because an earlier one failed.
      for (const k of Object.keys(a.steps)) {
        if (a.steps[k].status === "running") a.steps[k] = { ...a.steps[k], status: "skipped" };
      }
      if (e.action === "accept") {
        const bench = Object.values(a.steps).filter((x) => x.stage === "bench" && x.detail?.kind === "bench");
        const best = { ...s.best };
        for (const st of bench) {
          const r = (st.detail as { perFn: BenchFn[] }).perFn[0];
          if (r && r.changed !== false) best[r.fn] = { speedup: r.refNs / r.candNs, attempt: a.n };
        }
        s.best = best;
      }
      break;
    }
    case "run_finished":
      s.summary = e.summary;
      for (const a of s.attempts) for (const k of Object.keys(a.steps)) if (a.steps[k].status === "running") a.steps[k] = { ...a.steps[k], status: "skipped" };
      break;
  }
}

export type Action = { type: "events"; events: Event[] } | { type: "reset" };

export function reducer(s: RunState, act: Action): RunState {
  if (act.type === "reset") return initialRun();
  const next: RunState = { ...s, attempts: s.attempts.map((a) => ({ ...a })), logs: { ...s.logs } };
  // Copy-on-write for log arrays touched in this batch.
  const touched = new Set<string>();
  for (const e of act.events) {
    if (e.t === "stage_log") {
      const k = logKey(e.attempt, e.stage, e.fn);
      if (!touched.has(k)) {
        touched.add(k);
        next.logs[k] = [...(next.logs[k] ?? [])];
      }
    }
    apply(next, e);
  }
  return next;
}

export function isLive(s: RunState): boolean {
  return !!s.runId && !s.summary;
}

/** Which stage a pub fn has reached in the most recent attempt, for the left rail. */
export function fnStatus(s: RunState, fn: string): "waiting" | "proved" | "regressed" | "failed" | "running" | "kept" {
  if (s.best[fn]) return "proved";
  if (s.summary) return "kept";
  const a = s.attempts[s.attempts.length - 1];
  if (!a) return "waiting";
  const k = a.steps[stepKey("kani", fn)] ?? a.steps[stepKey("bench", fn)] ?? a.steps[stepKey("proptest", fn)];
  if (!k) return "waiting";
  if (k.status === "running") return "running";
  if (k.status === "fail") return k.stage === "bench" ? "regressed" : "failed";
  return "waiting";
}
