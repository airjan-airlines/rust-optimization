// Prints the TypeScript prompt builders' output for prompt_input.json (parity check).
import fs from "node:fs";
import * as P from "../../../orchestrator/src/prompt.ts";
const inp = JSON.parse(fs.readFileSync(new URL("./prompt_input.json", import.meta.url), "utf8"));
const out = {
  system: P.systemPrompt("default"),
  system_bold: P.systemPrompt("bold"),
  user: P.userPrompt(inp),
  verus_user: P.verusUserPrompt(inp),
  verus_repair: P.verusRepairPrompt(inp, inp.repair),
  lift_user: P.liftUserPrompt(inp.lift),
  verus_system: P.verusSystemPrompt("default"),
  lift_system: P.liftSystemPrompt(),
};
process.stdout.write(JSON.stringify(out));
