// Prompt builder (SPEC 6.2). Each turn gets: the reference + annotations, the equivalence
// rules, the frozen types, the current best and its numbers, every earlier attempt with its
// verdict and counterexample, and the guardrails stated plainly.
import type { AttemptRecord, BenchFn, EntrySpec } from "../../shared/events.ts";

export const PROPOSAL_SCHEMA = {
  type: "object",
  properties: {
    observation: { type: "string", description: "What is slow in the current best version and why." },
    strategy: { type: "string", description: "The one idea this attempt tries, in one line." },
    changes: { type: "array", items: { type: "string" }, description: "Concrete edits, one per item." },
    edge_cases_considered: {
      type: "array",
      items: { type: "string" },
      description: "Input classes you checked the new code against, e.g. 'empty slice', 'len == bound', 'u64::MAX'.",
    },
    response_to_feedback: {
      type: "string",
      description: "How this attempt addresses the last failure (name the counterexample). Empty on the first attempt.",
    },
    confidence: { type: "string", enum: ["low", "medium", "high"] },
    code: { type: "string", description: "The whole replacement module (Rust source)." },
  },
  required: ["observation", "strategy", "changes", "edge_cases_considered", "response_to_feedback", "confidence", "code"],
  additionalProperties: false,
} as const;

export const SYSTEM_PROMPT = `You are a performance engineer optimizing small, pure Rust functions.
Every version you write is checked by machines, in this order:
1. Static guardrails (syn) — rules below; any hit rejects the attempt.
2. Compile (rustc, edition 2021).
3. Differential property tests: ~10,000 inputs, reference(x) == yours(x), biased toward edge values.
4. Benchmark against the current best version (release, LTO). Throughput over a fixed-seed batch of
   ~1,024 random valid inputs: integers have log-uniform magnitude (small values are common), slices
   have uniformly random length in 0..=bound. To be accepted, at least one function you CHANGED must
   be faster by the required margin and no changed function may regress beyond the limit. Functions
   whose code you leave identical to the current best are ignored by the benchmark.
5. Kani bounded model checking: a proof that your version equals the reference for EVERY input allowed
   by @bound and @requires. Not a test: one wrong input anywhere and it produces a counterexample.

Equivalence means, for every pub fn and every allowed input:
- identical return values (==), including the exact error variant and every tuple field;
- identical contents of every &mut parameter after the call — INCLUDING elements you did not mean to
  touch (if the reference leaves bytes untouched, you must leave them untouched too);
- no panic, no arithmetic overflow (overflow checks are ON: use wrapping_*/checked_* where you mean it),
  no out-of-bounds indexing, and every loop finishing within the @unwind bound.

Guardrails (enforced in code, before compiling):
- Keep exactly the same set of pub fns with identical signatures. No new pub items: helpers, consts and
  statics must be private.
- The frozen types shown below are imported automatically (\`use crate::types::*;\`). Do not redefine them.
- Allowed: integer and bit operations, loops, match, slices and arrays, private helper fns, private const
  and (non-mut) static lookup tables, core methods (leading_zeros, wrapping_add, from_le_bytes, ...),
  core::/std:: paths under cmp, num, ops, convert, hint, mem, iter, option, result, array, slice.
- Forbidden: unsafe, raw pointers, std::arch / SIMD intrinsics, any external crate, I/O or printing,
  static mut, Cell/RefCell, Vec/String/Box or any heap type, floats, recursion (direct or mutual),
  impl/trait/mod blocks, macros other than assert!/assert_eq!/debug_assert!/panic!/unreachable!/matches!,
  attributes other than #[inline]/#[inline(always)]/#[cold]/#[allow]/#[derive]/#[must_use]/doc comments,
  any #[cfg]/cfg!(), and any reference to the original (no \`reference::\`, \`best::\`, \`crate::\` paths
  other than crate::types).
- At most 300 lines.

How to work:
- Try ONE clear idea per attempt and say what it is in "strategy". Build on the current best version.
- Read the history: never repeat an idea that already failed for the same reason. When the last attempt
  produced a counterexample, explain the exact cause in "response_to_feedback" and fix it.
- List in "edge_cases_considered" the input classes you actually reasoned about (lengths 0, 1, bound;
  zero; type maxima; values that hit every branch of the reference).
- Return the WHOLE module in "code": every pub fn, plus any helpers it needs. Plain Rust source, no
  markdown fences.`;

/** Appended to the system prompt with `--style bold`. Asks for ambition, never for wrong code. */
export const BOLD_STYLE = `

Style for this run: BOLD.
- Go for big wins: aim for 2x or more on at least one function, not a few percent. Small tweaks are
  not interesting here.
- Prefer aggressive restructurings over polishing: lookup tables, branchless bit tricks, reading or
  writing several bytes at once (from_le_bytes / to_le_bytes on fixed-size chunks), fast paths for the
  common case with a fallback for the rest, unrolling, removing loops entirely.
- Risky tricks are welcome. Every attempt is checked by property tests and a Kani proof, and if you get
  an edge case wrong you will get the exact failing input back on the next turn, so a failed attempt is
  cheap. Do not water an idea down to make it safer; make it as correct as you can, then ship it.
- Still follow every rule above; a guardrail violation wastes an attempt without teaching anything.`;

export function systemPrompt(style?: string): string {
  return style === "bold" ? SYSTEM_PROMPT + BOLD_STYLE : SYSTEM_PROMPT;
}

function fmtBench(b: BenchFn[] | null): string {
  if (!b || b.length === 0) return "(not benchmarked yet: the current best IS the reference)";
  return b.map((x) => `- ${x.fn}: reference ${x.refNs.toFixed(2)} ns/call, best ${x.candNs.toFixed(2)} ns/call`).join("\n");
}

function fmtEntry(e: EntrySpec): string {
  const parts = [`- \`${e.signature}\``];
  const b = Object.entries(e.bounds);
  if (b.length) parts.push(`  bounds: ${b.map(([k, v]) => `${k}.len() in 0..=${v}`).join(", ")}`);
  if (e.requires.length) parts.push(`  requires: ${e.requires.join(" && ")}`);
  parts.push(`  loop bound (@unwind): ${e.unwind} iterations per loop`);
  return parts.join("\n");
}

function fmtAttempt(a: AttemptRecord): string {
  const lines = [`### Attempt ${a.attempt}: ${a.strategy || "(no strategy)"}`, `verdict: ${a.verdict}${a.failedStage ? ` (failed at: ${a.failedStage})` : ""}`, `reason: ${a.reason}`];
  if (a.edgeCases.length) lines.push(`edge cases it listed: ${a.edgeCases.join("; ")}`);
  if (a.counterexample) {
    const c = a.counterexample;
    lines.push(`counterexample:\n  input:    ${c.input}\n  expected: ${c.expected}  (reference)\n  got:      ${c.got}  (attempt ${a.attempt})\n  failed property: ${c.failedProperty}`);
  }
  if (a.feedback) lines.push(`details:\n${a.feedback}`);
  return lines.join("\n");
}

export type PromptInput = {
  attempt: number;
  maxAttempts: number;
  reference: string;
  entries: EntrySpec[];
  frozenTypes: string;
  bestCode: string;
  bestBench: BenchFn[] | null;
  bestAttempt: number | null;
  history: AttemptRecord[];
  minGainPct: number;
  maxRegressPct: number;
};

export function userPrompt(p: PromptInput): string {
  const last = p.history[p.history.length - 1];
  const sections = [
    `# Attempt ${p.attempt} of ${p.maxAttempts}`,
    `Required: a changed function at least ${p.minGainPct}% faster than the current best; no changed function more than ${p.maxRegressPct}% slower.`,
    `## Entry points (frozen signatures)\n${p.entries.map(fmtEntry).join("\n")}`,
    `## Frozen types (types.rs, imported for you; do not redefine)\n\`\`\`rust\n${p.frozenTypes.trim() || "// (none)"}\n\`\`\``,
    `## Reference module (the specification; annotations are in the doc comments)\n\`\`\`rust\n${p.reference.trim()}\n\`\`\``,
    p.bestAttempt === null
      ? `## Current best\nThe reference itself (nothing accepted yet).\n${fmtBench(p.bestBench)}`
      : `## Current best (accepted at attempt ${p.bestAttempt}; proved equivalent)\n${fmtBench(p.bestBench)}\n\`\`\`rust\n${p.bestCode.trim()}\n\`\`\``,
    p.history.length
      ? `## History (oldest first)\n${p.history.map(fmtAttempt).join("\n\n")}`
      : `## History\nThis is the first attempt.`,
  ];
  if (last && last.verdict !== "accept" && last.code) {
    sections.push(`## Your previous attempt's code (attempt ${last.attempt}, ${last.verdict})\n\`\`\`rust\n${last.code.trim()}\n\`\`\``);
  }
  sections.push(
    last?.counterexample
      ? `Fix the failure above first: the counterexample input must now produce exactly the reference's output. Then make it fast.`
      : last && last.verdict === "reject_slower"
        ? `The last attempt was correct but not fast enough. Try a different idea that removes more work.`
        : `Propose your optimization.`,
  );
  return sections.join("\n\n");
}

// ---------------------------------------------------------------- Verus mode

import fs from "node:fs";
import { fileURLToPath } from "node:url";
import path from "node:path";
import type { VerusDetail, Violation } from "../../shared/events.ts";
import type { VerusContext } from "./proposers/types.ts";

const PROMPTS = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../prompts");
const readPrompt = (f: string) => {
  try {
    return fs.readFileSync(path.join(PROMPTS, f), "utf8");
  } catch {
    return "";
  }
};
let verusRef: string | null = null;
/** The Verus guide plus the vstd signature index (static, so the API can cache it). */
export function verusReference(): string {
  verusRef ??= `${readPrompt("verus_guide.md")}\n\n${readPrompt("vstd_index.md")}`;
  return verusRef;
}

export const VERUS_SYSTEM_PROMPT = `You are a performance engineer who also writes machine-checked proofs in Verus.
You optimize Rust functions, and for each optimized function you write the Verus proof that it returns
exactly what the original returns, for every input.

Every version you write is checked by machines, in this order:
1. Guardrails: same pub fns, same signatures (including the return-value name), same requires/ensures
   token for token, no assume/admit/external/cfg, no redefining names from the lifted reference or the
   frozen types, no new pub items. Any hit rejects the attempt.
2. Compile (rustc; ghost code is erased).
3. Differential tests: ~10,000 inputs, original(x) == yours(x). A mismatch gives you the exact input.
4. Benchmark against the current best (release, LTO). At least one function you CHANGED must be faster by
   the required margin and no changed function may regress beyond the limit; unchanged functions are ignored.
5. Verus: your module must verify. Each proved entry point's ensures pins its output to the spec, so a
   successful proof means your function equals the original on EVERY input (not just the tested ones).

If steps 1-4 pass but the proof fails, you get the Verus errors back and a few rounds to fix the proof
(keep the code, fix the annotations). Write the proof together with the code from the start: loop
invariants, decreases clauses, lemmas, bit_vector/nonlinear_arith asserts.

Rules for the code itself:
- Keep exactly the same pub fns with identical signatures. Helpers, lemmas, spec fns, consts must be private.
- The frozen types and everything the lifted reference defines are imported for you
  (\`use crate::types::*; use crate::vref::*;\`). Use the reference's spec fns and lemmas; do not copy or
  redefine them. Give your own helpers and lemmas new names.
- Verified code must avoid what Verus cannot handle (most iterator adapters, closures over iterators,
  formatting, trait objects). Index loops, arrays, slices, integer and bit operations are all fine.
- No I/O, no external crates, no unsafe unless the original uses it, no recursion without \`decreases\`.
- At most 1500 lines.

How to work:
- One clear optimization idea per attempt, built on the current best version. Say it in "strategy".
- Read the history; never repeat an idea that failed for the same reason. When a test found a failing
  input, explain the cause in "response_to_feedback" and fix it.
- Return the WHOLE module in "code": the \`verus! { ... }\` block with every entry point, its proof and
  helpers, plus any tested-only functions as plain Rust outside it. No markdown fences.

The rest of this message is reference material: a Verus guide and an index of vstd lemmas and specs.

`;

export const LIFT_SYSTEM_PROMPT = `You write Verus specifications and proofs for existing Rust code, WITHOUT changing the code.
Your output, the "lifted reference", is the original module with ghost annotations added:
- spec functions describing what each pub fn returns (\`pub open spec fn\`),
- for each pub fn: a named return value and an \`ensures\` that pins every output exactly,
  e.g. \`pub fn f(x: u64) -> (r: u64) ensures r == spec_f(x)\`, and for a \`&mut\` parameter p a clause
  like \`p@ == spec_f_out(old(p)@, x)\`,
- loop invariants, decreases clauses, proof blocks, asserts and lemmas so that Verus proves it.

Hard rules (checked by machine):
- The executable code must stay EXACTLY the original: rustc erases ghost code and the result is compared
  token for token with the original. Do not reorder, rename, simplify or "fix" anything. Only add
  annotations: ensures/requires on signatures, invariant/decreases on loops, \`proof { }\` blocks,
  \`assert(...)\` statements, ghost variables, and new spec/proof functions.
- Entry points (pub fns) must have NO requires: the original accepts every input.
- Every spec and proof function must be \`pub\` (candidates import them). Names must not clash with the
  original's items.
- No assume, admit, external_body, assume_specification, cfg.
- A spec may simply mirror the code (a recursive spec fn that does what the loop does is fine): what
  matters is that it determines the output exactly. Simple, code-shaped specs are easier to prove.
- If a function cannot be verified (unsupported std calls, strings, iterators), leave it OUTSIDE
  \`verus! { }\` as plain Rust, unchanged; it will be checked by tests only. Prefer proving as many
  functions as you can. Plain functions cannot be called from inside verus!, so if a proved function
  calls a helper, the helper must be inside verus! too.

File shape:
use vstd::prelude::*;
verus! {
  ...spec fns, lemmas, and the proved pub fns (original code + annotations)...
} // verus!
...tested-only functions, verbatim...

Return the whole file in "code" (no markdown fences). Put your reasoning about the specs in
"observation", and what you changed since the last round in "response_to_feedback".

The rest of this message is reference material: a Verus guide and an index of vstd lemmas and specs.

`;

export function verusSystemPrompt(style?: string): string {
  return VERUS_SYSTEM_PROMPT + (style === "bold" ? BOLD_STYLE.replace("a Kani proof", "a Verus proof") : "") + "\n\n" + verusReference();
}
export function liftSystemPrompt(): string {
  return LIFT_SYSTEM_PROMPT + verusReference();
}

function fmtVerus(d: VerusDetail | null | undefined): string {
  if (!d) return "(no Verus output)";
  const head = `Verus verdict: ${d.verdict} (${d.verified} verified, ${d.errors} errors${d.failedFns.length ? `; failing: ${d.failedFns.join(", ")}` : ""})`;
  const msgs = d.messages.length ? d.messages.map((m) => m.text).join("\n\n") : (d.raw ?? "").slice(-4000);
  return `${head}\n${msgs}`.slice(0, 12000);
}

function fmtViolations(v?: Violation[]): string {
  return (v ?? []).map((x) => `- line ${x.line} [${x.rule}]: ${x.msg}`).join("\n");
}

function fmtVerusAttempt(a: AttemptRecord): string {
  const lines = [`### Attempt ${a.attempt}: ${a.strategy || "(no strategy)"}`, `verdict: ${a.verdict}${a.failedStage ? ` (failed at: ${a.failedStage})` : ""}`, `reason: ${a.reason}`];
  if (a.counterexample) {
    const c = a.counterexample;
    lines.push(`counterexample:\n  input:    ${c.input}\n  expected: ${c.expected}  (original)\n  got:      ${c.got}`);
  }
  if (a.feedback) lines.push(`details:\n${a.feedback.slice(0, 6000)}`);
  return lines.join("\n");
}

export type VerusPromptInput = PromptInput & { verus: VerusContext };

export function verusUserPrompt(p: VerusPromptInput): string {
  const last = p.history[p.history.length - 1];
  const specs = p.entries
    .map((e) => {
      const s = p.verus.specs[e.name];
      return s
        ? `- \`${e.name}\` (PROVED entry): keep signature \`${s.sig}\`\n  requires: ${s.requires.length ? s.requires.join(", ") : "(none)"}\n  ensures:  ${s.ensures.join(", ")}`
        : `- \`${e.name}\` (TESTED ONLY: the reference has no proof; keep it plain Rust or prove it, tests decide)`;
    })
    .join("\n");
  const sections = [
    `# Attempt ${p.attempt} of ${p.maxAttempts}`,
    `Required: a changed function at least ${p.minGainPct}% faster than the current best; no changed function more than ${p.maxRegressPct}% slower.`,
    `## Entry points and their contracts (copy requires/ensures verbatim)\n${specs}`,
    `## Frozen types (types.rs, imported for you; do not redefine)\n\`\`\`rust\n${p.frozenTypes.trim() || "// (none)"}\n\`\`\``,
    `## Original module (ground truth for tests and benchmarks)\n\`\`\`rust\n${p.reference.trim()}\n\`\`\``,
    `## Lifted reference (the original plus specs and proofs; its pub spec fns and lemmas are in scope for you)\n\`\`\`rust\n${p.verus.vref.trim()}\n\`\`\``,
    p.bestAttempt === null
      ? `## Current best\nThe lifted reference itself (nothing accepted yet).\n${fmtBench(p.bestBench)}`
      : `## Current best (accepted at attempt ${p.bestAttempt}; verified)\n${fmtBench(p.bestBench)}\n\`\`\`rust\n${p.bestCode.trim()}\n\`\`\``,
    p.history.length ? `## History (oldest first)\n${p.history.map(fmtVerusAttempt).join("\n\n")}` : `## History\nThis is the first attempt.`,
  ];
  if (last && last.verdict !== "accept" && last.code) {
    sections.push(`## Your previous attempt's code (attempt ${last.attempt}, ${last.verdict})\n\`\`\`rust\n${last.code.trim()}\n\`\`\``);
  }
  sections.push(
    last?.counterexample
      ? `Fix the failure above first: the failing input must produce exactly the original's output. Then make it fast, with its proof.`
      : last && last.verdict === "reject_slower"
        ? `The last attempt was correct but not fast enough. Try a different idea that removes more work, with its proof.`
        : `Propose your optimization with its Verus proof.`,
  );
  return sections.join("\n\n");
}

export function verusRepairPrompt(p: VerusPromptInput, r: { code: string; detail: VerusDetail | null; violations?: Violation[]; compile?: string; round: number; maxRounds: number }): string {
  const base = verusUserPrompt(p);
  const problem = r.violations?.length
    ? `The guardrails rejected the repaired version:\n${fmtViolations(r.violations)}`
    : r.compile
      ? `The repaired version did not compile:\n${r.compile.slice(0, 6000)}`
      : fmtVerus(r.detail);
  return `${base}

# PROOF REPAIR, round ${r.round} of ${r.maxRounds}
Your code for this attempt already passed the differential tests and the benchmark. Only the proof is
missing. Keep the executable code the same (changing it reruns tests and the benchmark; only do it if the
code cannot be proved as written) and fix the annotations: invariants, decreases, asserts, lemmas.

## Your candidate
\`\`\`rust
${r.code.trim()}
\`\`\`

## What failed
${problem}

Return the whole fixed module in "code". In "response_to_feedback", name each error and how you fixed it.`;
}

export function liftUserPrompt(p: { reference: string; frozenTypes: string; entries: EntrySpec[]; round: number; maxRounds: number; previous?: { code: string; violations?: Violation[]; detail?: VerusDetail | null } }): string {
  const sections = [
    `# Lift the reference into Verus (round ${p.round} of ${p.maxRounds})`,
    `Entry points: ${p.entries.map((e) => `\`${e.signature}\``).join(", ")}`,
    `## Frozen types (types.rs, imported for you as \`use crate::types::*;\`; do not redefine)\n\`\`\`rust\n${p.frozenTypes.trim() || "// (none)"}\n\`\`\``,
    `## Original module (keep every executable token exactly)\n\`\`\`rust\n${p.reference.trim()}\n\`\`\``,
  ];
  if (p.previous) {
    const problem = p.previous.violations?.length ? `Rejected by the checks:\n${fmtViolations(p.previous.violations)}` : fmtVerus(p.previous.detail);
    sections.push(`## Your previous version\n\`\`\`rust\n${p.previous.code.trim()}\n\`\`\`\n\n## What failed\n${problem}\n\nFix it. If one function resists, move it outside verus! (tested only) rather than giving up on the others.`);
  } else {
    sections.push(`Write the lifted reference.`);
  }
  return sections.join("\n\n");
}
