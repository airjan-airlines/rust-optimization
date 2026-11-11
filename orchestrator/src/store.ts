// Run registry: every event is appended to runs/<runId>.jsonl and fanned out to live
// SSE subscribers. Saved runs replay from the same file.
import fs from "node:fs";
import path from "node:path";
import type { Event } from "../../shared/events.ts";
import { RUNS } from "./paths.ts";
import type { Run } from "./run.ts";

type Sub = (e: Event) => void;

export class RunLog {
  readonly events: Event[] = [];
  private subs = new Set<Sub>();
  done = false;
  run?: Run;
  constructor(readonly id: string, private file: string | null) {}

  push(e: Event) {
    this.events.push(e);
    if (this.file) fs.appendFileSync(this.file, JSON.stringify(e) + "\n");
    if (e.t === "run_finished") this.done = true;
    for (const s of this.subs) s(e);
  }
  subscribe(s: Sub): () => void {
    this.subs.add(s);
    return () => this.subs.delete(s);
  }
}

export class Store {
  private live = new Map<string, RunLog>();
  constructor() {
    fs.mkdirSync(RUNS, { recursive: true });
  }

  create(id: string, persist = true): RunLog {
    const log = new RunLog(id, persist ? path.join(RUNS, `${id}.jsonl`) : null);
    this.live.set(id, log);
    return log;
  }

  get(id: string): RunLog | null {
    if (!/^[\w.-]+$/.test(id)) return null;
    const l = this.live.get(id);
    if (l) return l;
    const f = path.join(RUNS, `${id}.jsonl`);
    if (!fs.existsSync(f)) return null;
    const log = new RunLog(id, null);
    for (const line of fs.readFileSync(f, "utf8").split("\n")) if (line.trim()) log.push(JSON.parse(line));
    log.done = true;
    return log;
  }

  list() {
    return fs
      .readdirSync(RUNS)
      .filter((f) => f.endsWith(".jsonl"))
      .map((f) => {
        const id = f.replace(/\.jsonl$/, "");
        const p = path.join(RUNS, f);
        const first = fs.readFileSync(p, "utf8").split("\n", 1)[0];
        let corpusId: string | undefined;
        let proposer: string | undefined;
        try {
          const e = JSON.parse(first);
          corpusId = e.corpusId;
          proposer = e.versions?.proposer;
        } catch {}
        return { id, corpusId, proposer, mtime: fs.statSync(p).mtimeMs, live: this.live.get(id)?.done === false };
      })
      .sort((a, b) => b.mtime - a.mtime);
  }
}

export function newRunId(tag = "run"): string {
  const d = new Date();
  const p = (n: number) => String(n).padStart(2, "0");
  const stamp = `${d.getFullYear()}${p(d.getMonth() + 1)}${p(d.getDate())}-${p(d.getHours())}${p(d.getMinutes())}${p(d.getSeconds())}`;
  return `${stamp}-${tag.replace(/[^\w-]/g, "")}-${Math.random().toString(36).slice(2, 6)}`;
}
