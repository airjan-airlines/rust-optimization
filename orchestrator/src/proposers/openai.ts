// OpenAI proposer: Responses API, streamed reasoning summaries, strict JSON-schema output.
// Reasoning models reject `temperature` when reasoning effort is above "none", so
// temperature is only sent for effort "none"; variety comes from the attempt history.
import OpenAI from "openai";
import { z } from "zod";
import type { Proposal, RunOptions } from "../../../shared/events.ts";
import { PROPOSAL_SCHEMA, systemPrompt, userPrompt, verusSystemPrompt, verusUserPrompt, verusRepairPrompt, liftSystemPrompt, liftUserPrompt } from "../prompt.ts";
import { isFatalApiError, isTransientApiError } from "../apierr.ts";

/** Waits between resends after a network failure (seconds). About 6.5 minutes in total. */
const NET_BACKOFF_S = [10, 30, 60, 120, 180];

function sleep(ms: number, signal: AbortSignal): Promise<void> {
  return new Promise((resolve, reject) => {
    if (signal.aborted) return reject(new Error("aborted"));
    const t = setTimeout(resolve, ms);
    signal.addEventListener("abort", () => (clearTimeout(t), reject(new Error("aborted"))), { once: true });
  });
}
import type { LiftContext, ProposeContext, Proposer } from "./types.ts";

export const DEFAULT_MODEL = "gpt-6-astra";
export const DEFAULT_EFFORT = "high";

const ProposalZ = z.object({
  observation: z.string(),
  strategy: z.string(),
  changes: z.array(z.string()),
  edge_cases_considered: z.array(z.string()),
  response_to_feedback: z.string(),
  confidence: z.enum(["low", "medium", "high"]),
  code: z.string().min(1),
});

/** Models sometimes wrap code in markdown fences despite instructions. */
function unfence(code: string): string {
  const m = /^\s*```(?:rust|rs)?\s*\n([\s\S]*?)\n```\s*$/.exec(code);
  return m ? m[1] : code;
}

export class OpenAIProposer implements Proposer {
  readonly name = "openai";
  readonly canRepair = true;
  readonly model: string;
  private client: OpenAI;
  private effort: string;
  private summaries = true;
  usage: Record<string, number> = {};

  constructor(private opts: RunOptions) {
    if (!process.env.OPENAI_API_KEY) throw new Error("OPENAI_API_KEY is not set (add it to .env in the repo root)");
    this.client = new OpenAI();
    this.model = opts.model || DEFAULT_MODEL;
    this.effort = opts.reasoningEffort || DEFAULT_EFFORT;
  }

  async propose(ctx: ProposeContext): Promise<Proposal> {
    const base = {
      attempt: ctx.attempt,
      maxAttempts: this.opts.maxAttempts,
      reference: ctx.reference,
      entries: ctx.entries,
      frozenTypes: ctx.frozenTypes,
      bestCode: ctx.best.code,
      bestBench: ctx.best.bench,
      bestAttempt: ctx.best.attempt,
      history: ctx.history,
      minGainPct: this.opts.minGainPct,
      maxRegressPct: this.opts.maxRegressPct,
    };
    if (ctx.prover === "verus" && ctx.verus) {
      const p = { ...base, verus: ctx.verus };
      const input = ctx.repair ? verusRepairPrompt(p, ctx.repair) : verusUserPrompt(p);
      return this.withRetries(ctx, verusSystemPrompt(this.opts.style), input);
    }
    const input = userPrompt({
      attempt: ctx.attempt,
      maxAttempts: this.opts.maxAttempts,
      reference: ctx.reference,
      entries: ctx.entries,
      frozenTypes: ctx.frozenTypes,
      bestCode: ctx.best.code,
      bestBench: ctx.best.bench,
      bestAttempt: ctx.best.attempt,
      history: ctx.history,
      minGainPct: this.opts.minGainPct,
      maxRegressPct: this.opts.maxRegressPct,
    });
    return this.withRetries(ctx, systemPrompt(this.opts.style), input);
  }

  async lift(ctx: LiftContext): Promise<Proposal> {
    const input = liftUserPrompt({ reference: ctx.reference, frozenTypes: ctx.frozenTypes, entries: ctx.entries, round: ctx.round, maxRounds: ctx.maxRounds, previous: ctx.previous });
    return this.withRetries(ctx, liftSystemPrompt(), input);
  }

  private async withRetries(ctx: { signal: AbortSignal; onThinking: (t: string) => void }, instructions: string, input: string): Promise<Proposal> {
    let lastErr: unknown;
    let badReplies = 0;
    let netFailures = 0;
    for (;;) {
      try {
        return await this.once(ctx, instructions, input, badReplies > 0 ? lastErr : undefined);
      } catch (e) {
        if (ctx.signal.aborted || isFatalApiError(e)) throw e;
        lastErr = e;
        // Network drops, server errors and rate limits: wait and resend the same prompt.
        // These are not the model's fault, so they must not use up the attempt.
        if (isTransientApiError(e)) {
          if (++netFailures > NET_BACKOFF_S.length) throw e;
          const wait = NET_BACKOFF_S[netFailures - 1];
          ctx.onThinking(`\n[API connection problem (${String((e as Error).message).slice(0, 120)}); retrying in ${wait} s, try ${netFailures} of ${NET_BACKOFF_S.length}]\n`);
          await sleep(wait * 1000, ctx.signal);
          continue;
        }
        // Organizations without verification cannot stream reasoning summaries: retry without.
        if (this.summaries && /summar|verif/i.test(String((e as Error).message))) {
          this.summaries = false;
          ctx.onThinking("\n[reasoning summaries unavailable for this API key; continuing without them]\n");
          continue;
        }
        if (++badReplies >= 2) throw e;
      }
    }
  }

  private async once(ctx: { signal: AbortSignal; onThinking: (t: string) => void }, instructions: string, input: string, prevErr: unknown): Promise<Proposal> {
    const note = prevErr ? `\n\nYour previous reply could not be used (${String((prevErr as Error).message).slice(0, 300)}). Reply again with valid JSON matching the schema.` : "";
    const req: any = {
      model: this.model,
      instructions,
      input: input + note,
      reasoning: { effort: this.effort, ...(this.summaries ? { summary: "auto" } : {}) },
      text: { format: { type: "json_schema", name: "proposal", strict: true, schema: PROPOSAL_SCHEMA } },
      max_output_tokens: 64_000,
      stream: true,
    };
    if (this.effort === "none" && this.opts.temperature !== undefined) req.temperature = this.opts.temperature;
    const stream: any = await this.client.responses.create(req, { signal: ctx.signal });
    let out = "";
    let parts = 0;
    let status = "";
    for await (const ev of stream) {
      switch (ev.type) {
        case "response.reasoning_summary_part.added":
          if (parts++ > 0) ctx.onThinking("\n\n");
          break;
        case "response.reasoning_summary_text.delta":
          ctx.onThinking(ev.delta ?? "");
          break;
        case "response.output_text.delta":
          out += ev.delta ?? "";
          break;
        case "response.completed":
        case "response.incomplete":
          status = ev.response?.status ?? ev.type;
          for (const [k, v] of Object.entries(ev.response?.usage ?? {})) if (typeof v === "number") this.usage[k] = (this.usage[k] ?? 0) + v;
          if (ev.type === "response.incomplete") throw new Error(`response incomplete: ${JSON.stringify(ev.response?.incomplete_details ?? {})}`);
          break;
        case "response.failed":
          throw new Error(`response failed: ${ev.response?.error?.message ?? "unknown"}`);
        case "error":
          throw new Error(ev.message ?? "stream error");
      }
    }
    if (!out) throw new Error(`empty output (status ${status || "unknown"})`);
    let parsed: unknown;
    try {
      parsed = JSON.parse(out);
    } catch {
      throw new Error("output was not valid JSON");
    }
    const p = ProposalZ.parse(parsed);
    return { ...p, code: unfence(p.code) };
  }
}
