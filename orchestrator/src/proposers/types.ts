import type { AttemptRecord, EntrySpec, Proposal, BenchFn } from "../../../shared/events.ts";

export type ProposeContext = {
  attempt: number;
  reference: string;
  entries: EntrySpec[];
  frozenTypes: string;
  best: { code: string; bench: BenchFn[] | null; attempt: number | null };
  history: AttemptRecord[];
  signal: AbortSignal;
  onThinking: (text: string) => void;
};

export interface Proposer {
  readonly name: string;
  readonly model: string;
  propose(ctx: ProposeContext): Promise<Proposal>;
}
