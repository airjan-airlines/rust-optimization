import path from "node:path";
import fs from "node:fs";
import type { RunOptions } from "../../../shared/events.ts";
import { CORPUS } from "../paths.ts";
import { ScriptedProposer } from "./scripted.ts";
import type { Proposer } from "./types.ts";

export async function makeProposer(opts: RunOptions, corpusId?: string): Promise<Proposer> {
  if (opts.proposer === "scripted") {
    const dir = corpusId ? path.join(CORPUS, corpusId) : "";
    if (!corpusId || !fs.existsSync(dir)) throw new Error("the scripted proposer needs a corpus case (it replays known_bad then known_good)");
    return ScriptedProposer.forCorpusCase(dir);
  }
  if (opts.proposer === "openai") {
    const modPath = "./openai.ts";
    const { OpenAIProposer } = await import(modPath).catch(() => ({ OpenAIProposer: null as any }));
    if (!OpenAIProposer) throw new Error("the OpenAI proposer is not built yet (phase 4); use --proposer scripted");
    return new OpenAIProposer(opts);
  }
  throw new Error(`unknown proposer \`${opts.proposer}\``);
}
