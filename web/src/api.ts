import type { EntrySpec, Event, RunOptions, Violation } from "../../shared/events.ts";

export type CorpusCase = { id: string; reference: string; meta: Record<string, string>; good: number; bad: number };
export type SavedRun = { id: string; corpusId?: string; proposer?: string; mtime: number; live: boolean };
export type Config = { defaults: RunOptions; versions: { kani: string; cbmc: string } };
export type CheckResult = { ok: boolean; entries: EntrySpec[]; violations: Violation[] };

async function j<T>(r: Response): Promise<T> {
  const v = await r.json();
  if (!r.ok) throw new Error(v.error ?? r.statusText);
  return v as T;
}

export const api = {
  config: () => fetch("/api/config").then((r) => j<Config>(r)),
  corpus: () => fetch("/api/corpus").then((r) => j<CorpusCase[]>(r)),
  runs: () => fetch("/api/runs").then((r) => j<SavedRun[]>(r)),
  check: (source: string) =>
    fetch("/api/check", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ source }) }).then((r) => j<CheckResult>(r)),
  start: (source: string, corpusId: string | undefined, options: Partial<RunOptions>) =>
    fetch("/api/runs", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ source, corpusId, options }) }).then((r) => j<{ runId: string }>(r)),
  stop: (id: string) => fetch(`/api/runs/${id}/stop`, { method: "POST" }).then((r) => j<{ ok: boolean }>(r)),
  exportUrl: (id: string) => `/api/runs/${id}.jsonl`,
};

/** Subscribe to a run's events. Events are delivered in batches (one per animation frame)
 *  so replaying thousands of saved events stays fast. */
export function subscribe(id: string, onBatch: (es: Event[]) => void, onEnd: () => void): () => void {
  const src = new EventSource(`/api/runs/${id}/events`);
  let buf: Event[] = [];
  let raf = 0;
  const flush = () => {
    raf = 0;
    if (buf.length) {
      const b = buf;
      buf = [];
      onBatch(b);
    }
  };
  src.onmessage = (m) => {
    buf.push(JSON.parse(m.data));
    if (!raf) raf = requestAnimationFrame(flush);
  };
  src.addEventListener("end", () => {
    flush();
    src.close();
    onEnd();
  });
  src.onerror = () => {
    // EventSource auto-reconnects; a finished run sends `end` first, so errors here mean
    // the server went away.
  };
  return () => {
    if (raf) cancelAnimationFrame(raf);
    src.close();
  };
}
