// Feeds hand-written candidates in order, as if an LLM had proposed them. Used for the
// phase 3 exit criterion and for testing the pipeline without an API key.
import fs from "node:fs";
import path from "node:path";
import type { Proposal } from "../../../shared/events.ts";
import type { ProposeContext, Proposer } from "./types.ts";

const sleep = (ms: number, signal: AbortSignal) =>
  new Promise<void>((res, rej) => {
    const t = setTimeout(res, ms);
    signal.addEventListener("abort", () => (clearTimeout(t), rej(new Error("aborted"))), { once: true });
  });

/** The leading `//!` comment of a candidate file, used as its "reasoning". */
function header(code: string): string {
  return code
    .split("\n")
    .filter((l) => l.startsWith("//!"))
    .map((l) => l.replace(/^\/\/!\s?/, ""))
    .join(" ")
    .trim();
}

export class ScriptedProposer implements Proposer {
  readonly name = "scripted";
  readonly model = "scripted (hand-written candidates)";
  private files: string[];
  constructor(files: string[]) {
    this.files = files;
  }

  /** known_bad files first (to exercise feedback), then known_good. */
  static forCorpusCase(caseDir: string, prover: string = "kani"): ScriptedProposer {
    if (prover === "verus") caseDir = path.join(caseDir, "verus");
    const ls = (d: string) =>
      fs.existsSync(d) ? fs.readdirSync(d).filter((f) => f.endsWith(".rs")).sort().map((f) => path.join(d, f)) : [];
    return new ScriptedProposer([...ls(path.join(caseDir, "known_bad")), ...ls(path.join(caseDir, "known_good"))]);
  }

  async propose(ctx: ProposeContext): Promise<Proposal> {
    const file = this.files[(ctx.attempt - 1) % Math.max(1, this.files.length)];
    if (!file) throw new Error("scripted proposer has no candidate files");
    const code = fs.readFileSync(file, "utf8");
    const h = header(code) || "Hand-written candidate.";
    const isBad = /BUG:/.test(h);
    const thinking = `Reading the current best version and ${ctx.history.length} earlier attempt(s). ` +
      `Trying candidate ${path.basename(file)}. ${isBad ? "(scripted: this one is known to be wrong)" : ""}`;
    for (const chunk of thinking.match(/.{1,24}/g) ?? []) {
      ctx.onThinking(chunk);
      await sleep(15, ctx.signal);
    }
    const last = ctx.history[ctx.history.length - 1];
    return {
      observation: h.replace(/BUG:.*?(\.|$)/, "").trim() || h,
      strategy: `Scripted candidate: ${path.basename(file, ".rs").replace(/_/g, " ")}`,
      changes: [h.split(". ")[0]],
      edge_cases_considered: ["empty input", "maximum values"],
      response_to_feedback: last?.counterexample
        ? `Previous attempt failed at ${last.failedStage} on input ${last.counterexample.input}.`
        : last
          ? `Previous attempt: ${last.reason}`
          : "",
      confidence: isBad ? "medium" : "high",
      code,
    };
  }
}
