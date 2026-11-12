// Event model (SPEC section 7), shared by the orchestrator and the web UI.
// The UI is a pure function of this append-only stream; runs/<runId>.jsonl stores it.

export type Stage = "llm" | "guard" | "compile" | "proptest" | "bench" | "kani";

export type ParamKind =
  | { k: "value"; ty: unknown }
  | { k: "refArray"; elem: unknown; len: number }
  | { k: "slice"; elem: unknown; bound: number }
  | { k: "mutSlice"; elem: unknown; bound: number }
  | { k: "mutArray"; elem: unknown; len: number };

export type EntrySpec = {
  name: string;
  signature: string;
  bounds: Record<string, number>;
  requires: string[];
  unwind: number;
  params?: { name: string; kind: ParamKind; tySrc: string }[];
  line?: number;
  slowHints?: string[];
};

export type Violation = { rule: string; line: number; msg: string };

export type Proposal = {
  observation: string;
  strategy: string;
  changes: string[];
  edge_cases_considered: string[];
  response_to_feedback: string;
  confidence: "low" | "medium" | "high";
  code: string;
};

export type Counterexample = {
  input: string;
  expected: string;
  got: string;
  failedProperty: string;
  class?: string;
  line?: number | null;
  file?: string | null;
  rawValues?: string[];
};

export type KaniCheck = {
  id: string;
  property: string;
  class: "equivalence" | "overflow" | "bounds" | "unwind" | "cover" | "panic" | "division" | "other";
  status: "SUCCESS" | "FAILURE" | "UNREACHABLE" | "SATISFIED" | "UNSATISFIABLE" | "UNDETERMINED" | string;
  file?: string | null;
  line?: number | null;
  function?: string | null;
};

export type KaniDetail = {
  kind: "kani";
  harness: string;
  /** "skipped": the reference's own proof was out of reach at these bounds (timeout or memory
   *  cap), so this function is accepted on property-test evidence only. */
  verdict: "proved" | "counterexample" | "timeout" | "vacuous" | "error" | "skipped";
  /** Candidate code for this function is token-identical to the reference (no Kani run). */
  identical?: boolean;
  /** Plain-language input assumptions of the proof (ASCII, length bounds, models used). */
  assumptions?: string[];
  peakRssMb?: number | null;
  outOfMemory?: boolean;
  checks: KaniCheck[];
  solver: string;
  solveMs: number;
  wallMs?: number;
  unwind?: number;
  attempts?: { solver: string; timedOut: boolean; ms: number }[];
  totals?: { checks: number; failed: number };
  reason?: string;
  counterexample?: Counterexample;
};

export type BenchFn = {
  fn: string;
  refNs: number;
  bestNs: number;
  candNs: number;
  ciPct: number;
  refCi?: number;
  bestCi?: number;
  candCi?: number;
  gainPct?: number;
  /** false when this function's reachable code is identical to the current best (noise only). */
  changed?: boolean;
  inputs?: number;
  extras?: number;
};

export type BenchDetail = { kind: "bench"; perFn: BenchFn[]; faster: boolean; reason: string };
export type GuardDetail = { kind: "guard"; violations: Violation[] };
export type CompileDetail = {
  kind: "compile";
  errors: { file: string | null; line: number | null; msg: string; rendered: string }[];
};
export type ProptestDetail = {
  kind: "proptest";
  cases: number;
  counterexample?: Counterexample;
  abort?: string;
  error?: string;
};
export type LlmDetail = { kind: "llm"; error?: string; model?: string; usage?: Record<string, number> };

export type StageDetail = KaniDetail | BenchDetail | GuardDetail | CompileDetail | ProptestDetail | LlmDetail;

export type RunOptions = {
  maxAttempts: number;
  /** Stop after this many attempts in a row without an accept, once one has been accepted. 0 = off. */
  plateau: number;
  minGainPct: number;
  maxRegressPct: number;
  kaniTimeoutSec: number;
  proptestCases: number;
  proposer: string;
  model?: string;
  /** OpenAI reasoning effort: low | medium | high | xhigh | max (model-dependent). */
  reasoningEffort?: string;
  temperature?: number;
  /** Prompt style: "default" (careful) or "bold" (asks for big, risky wins; the verifier catches mistakes). */
  style?: "default" | "bold";
};

export type RunSummaryFn = {
  fn: string;
  refNs: number | null;
  finalNs: number | null;
  speedup: number | null;
  proofMs: number;
  /** false when no accepted attempt changed this function. */
  changed?: boolean;
  /** Strongest evidence behind the final version of this function. */
  evidence?: "proved" | "tested_only" | "unchanged";
};

export type RunSummary = {
  outcome: "improved" | "no_improvement" | "setup_failed" | "contract_failed" | "stopped" | "error";
  reason: string;
  attempts: number;
  accepted: number;
  counterexamplesCaught: number;
  perFn: RunSummaryFn[];
  bestCode?: string;
  durationMs: number;
};

export type Decision = "accept" | "retry" | "reject_slower" | "give_up";

export type Event = (
  | { t: "run_started"; runId: string; source: string; corpusId?: string; options: RunOptions; versions: Versions }
  | { t: "contract_result"; ok: boolean; entries: EntrySpec[]; violations: Violation[] }
  | { t: "workspace_result"; ok: boolean; error?: string }
  | { t: "setup_started"; fns: string[] }
  | { t: "setup_result"; ok: boolean; refSanity: (KaniDetail & { fn: string })[] }
  | { t: "attempt_started"; attempt: number }
  | { t: "llm_thinking_delta"; attempt: number; text: string }
  | { t: "llm_proposal"; attempt: number; proposal: Proposal; diff: string; diffVsPrev: string; prevCode: string }
  | { t: "stage_started"; attempt: number; stage: Stage; fn?: string }
  | { t: "stage_log"; attempt: number; stage: Stage; fn?: string; line: string }
  | { t: "stage_result"; attempt: number; stage: Stage; fn?: string; ok: boolean; ms: number; detail: StageDetail }
  | { t: "decision"; attempt: number; action: Decision; reason: string; failedStage?: Stage; edgeCaseGap?: string }
  | { t: "run_finished"; summary: RunSummary }
) & { ts?: number };

export type Versions = { kani: string; cbmc: string; model: string; proposer: string };

/** Context handed to a proposer each turn (SPEC 6.2). */
export type AttemptRecord = {
  attempt: number;
  strategy: string;
  edgeCases: string[];
  verdict: Decision;
  failedStage?: Stage;
  reason: string;
  counterexample?: Counterexample;
  /** Longer tool output for the model: all violations, compiler errors, bench table. */
  feedback?: string;
  code: string;
};
