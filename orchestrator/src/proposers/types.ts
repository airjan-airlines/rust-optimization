import type { AttemptRecord, EntrySpec, Proposal, BenchFn, Prover, VerusDetail, Violation } from "../../../shared/events.ts";

/** Verus mode: what the lifted reference proves. */
export type VerusContext = {
  /** The lifted reference: the original code plus specs and proofs (Verus source). */
  vref: string;
  proved: string[];
  testedOnly: string[];
  specs: Record<string, { sig: string; requires: string[]; ensures: string[] }>;
};

export type ProposeContext = {
  attempt: number;
  reference: string;
  entries: EntrySpec[];
  frozenTypes: string;
  best: { code: string; bench: BenchFn[] | null; attempt: number | null };
  history: AttemptRecord[];
  signal: AbortSignal;
  onThinking: (text: string) => void;
  prover?: Prover;
  verus?: VerusContext;
  /** Proof repair: the candidate passed tests and the benchmark, but Verus rejected the proof. */
  repair?: { code: string; detail: VerusDetail | null; violations?: Violation[]; compile?: string; round: number; maxRounds: number };
};

/** Verus mode, setup: write specs and proofs for the original code (the "lifted reference"). */
export type LiftContext = {
  reference: string;
  entries: EntrySpec[];
  frozenTypes: string;
  round: number;
  maxRounds: number;
  previous?: { code: string; violations?: Violation[]; detail?: VerusDetail | null };
  signal: AbortSignal;
  onThinking: (text: string) => void;
};

export interface Proposer {
  readonly name: string;
  readonly model: string;
  /** Can it repair a proof (Verus) in follow-up rounds? */
  readonly canRepair?: boolean;
  propose(ctx: ProposeContext): Promise<Proposal>;
  lift?(ctx: LiftContext): Promise<Proposal>;
}
