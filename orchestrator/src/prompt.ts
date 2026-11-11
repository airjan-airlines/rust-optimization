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
