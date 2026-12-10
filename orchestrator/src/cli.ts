// Start command. Stop rule and gates are hot-swappable flags:
//   pnpm start -- --max-attempts 10 --plateau 2 --model gpt-x
//   pnpm run-case varint --proposer scripted
import fs from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import type { Event, RunOptions } from "../../shared/events.ts";
import { DEFAULT_OPTIONS } from "./run.ts";
import { serve, startRun } from "./server.ts";
import { Store } from "./store.ts";
import { ensureVlab, kaniVersions } from "./vlab.ts";
import { CORPUS, ROOT } from "./paths.ts";
import { DEFAULT_EFFORT, DEFAULT_MODEL } from "./proposers/openai.ts";

// .env in the repo root (OPENAI_API_KEY, optional OPENAI_MODEL / OPENAI_EFFORT).
try {
  process.loadEnvFile(path.join(ROOT, ".env"));
} catch {}

const { values: v, positionals } = parseArgs({
  // pnpm forwards a literal "--" when flags pass through `pnpm start -- ...`; drop it.
  args: process.argv.slice(2).filter((a) => a !== "--"),
  allowPositionals: true,
  options: {
    port: { type: "string", default: process.env.PORT ?? "8787" },
    "max-attempts": { type: "string" },
    plateau: { type: "string" },
    "min-gain": { type: "string" },
    "max-regress": { type: "string" },
    "kani-timeout": { type: "string" },
    cases: { type: "string" },
    proposer: { type: "string" },
    model: { type: "string" },
    effort: { type: "string" },
    temperature: { type: "string" },
    style: { type: "string" },
    prover: { type: "string" },
    "proof-repairs": { type: "string" },
    "lift-attempts": { type: "string" },
    "verus-rlimit": { type: "string" },
    "verus-timeout": { type: "string" },
    quiet: { type: "boolean", default: false },
    help: { type: "boolean", short: "h", default: false },
  },
});

const HELP = `usage:
  serve [flags]                 start the API + SSE server (UI talks to this)
  run <corpus-case|file.rs>     headless run, prints events

flags (defaults in brackets):
  --max-attempts N   attempt budget [${DEFAULT_OPTIONS.maxAttempts}]
  --plateau N        stop after N attempts in a row without an accept, once one was accepted; 0 = off [${DEFAULT_OPTIONS.plateau}]
  --min-gain PCT     a function must improve by at least this much [${DEFAULT_OPTIONS.minGainPct}]
  --max-regress PCT  no function may regress by more than this [${DEFAULT_OPTIONS.maxRegressPct}]
  --kani-timeout S   per harness, per solver [${DEFAULT_OPTIONS.kaniTimeoutSec}]
  --cases N          property-test cases [${DEFAULT_OPTIONS.proptestCases}]
  --proposer NAME    openai | scripted [${DEFAULT_OPTIONS.proposer}]
  --model ID         OpenAI model id [${DEFAULT_MODEL}]
  --effort E         reasoning effort: low|medium|high|xhigh|max [${DEFAULT_EFFORT}]
  --style S          prompt style: default | bold (ask for big, risky wins) [default]
  --prover P        verus | kani [${DEFAULT_OPTIONS.prover}]
  --proof-repairs N  Verus: LLM rounds to fix a failing proof per attempt [${DEFAULT_OPTIONS.proofRepairs}]
  --lift-attempts N  Verus: LLM rounds to lift a reference that has no corpus lifted version [${DEFAULT_OPTIONS.liftAttempts}]
  --verus-rlimit R   Verus: Z3 resource limit per function [${DEFAULT_OPTIONS.verusRlimit}]
  --verus-timeout S  Verus: wall-clock limit per verification [${DEFAULT_OPTIONS.verusTimeoutSec}]
  --temperature T    only used with --effort none (reasoning models reject it otherwise)
  --port N           server port [8787]`;

const num = (s: string | undefined) => (s === undefined ? undefined : Number(s));
const opts: RunOptions = Object.fromEntries(
  Object.entries({
    ...DEFAULT_OPTIONS,
    maxAttempts: num(v["max-attempts"]),
    plateau: num(v.plateau),
    minGainPct: num(v["min-gain"]),
    maxRegressPct: num(v["max-regress"]),
    kaniTimeoutSec: num(v["kani-timeout"]),
    proptestCases: num(v.cases),
    proposer: v.proposer,
    model: v.model ?? process.env.OPENAI_MODEL ?? DEFAULT_MODEL,
    reasoningEffort: v.effort ?? process.env.OPENAI_EFFORT ?? DEFAULT_EFFORT,
    temperature: num(v.temperature),
    style: v.style,
    prover: v.prover,
    proofRepairs: num(v["proof-repairs"]),
    liftAttempts: num(v["lift-attempts"]),
    verusRlimit: num(v["verus-rlimit"]),
    verusTimeoutSec: num(v["verus-timeout"]),
  }).map(([k, x]) => [k, x ?? (DEFAULT_OPTIONS as any)[k]]),
) as RunOptions;

if (opts.prover !== "verus" && opts.prover !== "kani") {
  console.error(`--prover must be "verus" or "kani" (got "${opts.prover}")`);
  process.exit(2);
}
if (opts.style !== "default" && opts.style !== "bold") {
  console.error(`--style must be "default" or "bold" (got "${opts.style}")`);
  process.exit(2);
}

function short(e: Event): string | null {
  const a = "attempt" in e ? `#${e.attempt} ` : "";
  switch (e.t) {
    case "run_started": return `run ${e.runId} (${e.versions.proposer}, kani ${e.versions.kani}) opts=${JSON.stringify(e.options)}`;
    case "contract_result": return `contract ${e.ok ? "ok" : "FAILED"}: ${e.entries.map((x) => x.name).join(", ")} ${e.violations.map((x) => `[${x.rule}@${x.line}]`).join(" ")}`;
    case "setup_result":
      if (e.verus) return `setup ${e.ok ? "ok" : "FAILED"} (verus, lifted reference: ${e.verus.lifted}${e.verus.liftRounds ? `, ${e.verus.liftRounds} round(s)` : ""}): proved ${e.verus.proved.join(", ") || "-"}; tested only ${e.verus.testedOnly.join(", ") || "-"}`;
      return `setup ${e.ok ? "ok" : "FAILED"}: ${e.refSanity.map((d) => `${d.fn}=${d.verdict}(${d.solveMs}ms)`).join(" ")}`;
    case "attempt_started": return `\n── attempt ${e.attempt}`;
    case "llm_proposal": return `${a}proposal: "${e.proposal.strategy}" (${e.proposal.confidence}), diff ${e.diff.split("\n").length} lines`;
    case "stage_result": {
      const d: any = e.detail;
      const extra = e.stage === "verus" ? ` ${d.verdict} (${d.verified} verified, ${d.errors} errors${d.failedFns?.length ? `: ${d.failedFns.join(",")}` : ""}) round ${d.round ?? 0}` : e.stage === "kani" ? ` ${d.verdict} ${d.solveMs}ms ${d.solver}` : e.stage === "bench" && d.perFn?.[0] ? ` best ${d.perFn[0].bestNs?.toFixed(2)}ns → cand ${d.perFn[0].candNs?.toFixed(2)}ns (${d.perFn[0].gainPct}%)` : d.counterexample ? ` cex: ${d.counterexample.input}` : "";
      return `${a}  ${e.ok ? "✓" : "✗"} ${e.stage}${e.fn ? `[${e.fn}]` : ""} ${e.ms}ms${extra}`;
    }
    case "decision": return `${a}→ ${e.action.toUpperCase()}: ${e.reason}${e.edgeCaseGap ? `\n   note: ${e.edgeCaseGap}` : ""}`;
    case "run_finished": return `\n══ finished: ${e.summary.outcome} — ${e.summary.reason}; ${e.summary.accepted}/${e.summary.attempts} accepted, ${e.summary.counterexamplesCaught} counterexamples caught, ${(e.summary.durationMs / 1000).toFixed(1)}s\n${e.summary.perFn.map((f) => `   ${f.fn.padEnd(14)} ${f.refNs?.toFixed(2) ?? "-"}ns → ${f.finalNs?.toFixed(2) ?? "-"}ns  x${f.speedup?.toFixed(2) ?? "-"}${f.changed === false ? " (unchanged)" : ""}  ${f.evidence === "tested_only" ? "TESTED ONLY (no proof)" : f.evidence === "unchanged" ? "" : `proof ${f.proofMs}ms`}`).join("\n")}${e.summary.llmCalls !== undefined ? `\n   model calls: ${e.summary.llmCalls}` : ""}`;
    default: return null;
  }
}

async function main() {
  const cmd = positionals[0];
  if (v.help || !cmd) return console.log(HELP);
  ensureVlab();
  const cfg = { port: Number(v.port), defaults: opts, kani: kaniVersions() };
  if (cmd === "serve") {
    serve(cfg);
    console.error(`[orchestrator] run defaults: ${JSON.stringify(opts)}`);
    return;
  }
  if (cmd === "run") {
    const target = positionals[1];
    if (!target) throw new Error("run needs a corpus case or a .rs file");
    let source: string;
    let corpusId: string | undefined;
    if (fs.existsSync(path.join(CORPUS, target, "reference.rs"))) {
      corpusId = target;
      source = fs.readFileSync(path.join(CORPUS, target, "reference.rs"), "utf8");
    } else {
      source = fs.readFileSync(target, "utf8");
    }
    const counts: Record<string, number> = {};
    const { id, run, done } = await startRun(new Store(), cfg, source, corpusId, {}, (e) => {
      counts[e.t] = (counts[e.t] ?? 0) + 1;
      if (!v.quiet) {
        const s = short(e);
        if (s) console.log(s);
      }
    });
    for (const sig of ["SIGINT", "SIGTERM"] as const) process.on(sig, () => run.stop("interrupted"));
    const summary = await done;
    console.log(`\nevents: ${JSON.stringify(counts)}\nlog: runs/${id}.jsonl`);
    process.exit(summary.outcome === "error" ? 1 : 0);
  }
  console.log(HELP);
}

main().catch((e) => {
  console.error(e);
  process.exit(1);
});
