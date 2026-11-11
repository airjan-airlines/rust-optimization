// SPEC 6.1: when a counterexample's input class is missing from the model's
// `edge_cases_considered`, point out the gap. This is a heuristic: we describe the failing
// input with a few coarse features and look for any of them in the model's list.
import type { Counterexample } from "../../shared/events.ts";

type Feature = { label: string; words: RegExp };

export function inputFeatures(c: Counterexample): Feature[] {
  const f: Feature[] = [];
  const lists = [...c.input.matchAll(/(\w+) = \[([^\]]*)\]/g)];
  for (const [, name, body] of lists) {
    const items = body.trim() === "" ? [] : body.split(",").map((x) => x.trim());
    const n = items.length;
    if (n === 0) f.push({ label: `empty \`${name}\``, words: /empty|len(gth)?\s*(==|=|is)?\s*0|zero[- ]length|no bytes/i });
    else f.push({ label: `\`${name}\` of length ${n}`, words: new RegExp(`len(gth)?\\D{0,12}${n}\\b|\\b${n}[- ]byte|\\b${n}(th|st|nd|rd)\\b|${n} (bytes|elements|values)`, "i") });
    const nums = items.map((x) => Number(x));
    if (n > 1 && nums.every((x) => x === nums[0])) f.push({ label: `all elements equal`, words: /equal|duplicate|same value|all .*same/i });
    if (n > 1 && nums.slice(0, -1).every((x, i) => i === 0 || nums[i - 1] <= x)) f.push({ label: `mostly sorted input`, words: /sorted|ascending|already/i });
    if (nums.some((x) => x >= 0x80 && x <= 0xff)) f.push({ label: `continuation bytes (>= 0x80)`, words: /continu|high bit|0x80|msb/i });
  }
  const scalars = [...c.input.matchAll(/(\w+) = (-?\d+)(?=,|$)/g)];
  for (const [, name, v] of scalars) {
    const x = BigInt(v);
    if (x === 0n) f.push({ label: `\`${name}\` = 0`, words: /\bzero\b|\b0\b|== ?0/i });
    else if (x < 0n) f.push({ label: `negative \`${name}\``, words: /negative|signed|min/i });
    else if (x >= 1n << 63n || x === (1n << 32n) - 1n || x === (1n << 64n) - 1n) f.push({ label: `\`${name}\` near the type maximum`, words: /max|overflow|large|2\^|top bit|high bit/i });
  }
  if (/panic/i.test(c.got)) f.push({ label: "a panic in the candidate", words: /panic|overflow|out of bounds|index/i });
  if (/overflow/i.test(c.failedProperty)) f.push({ label: "arithmetic overflow", words: /overflow|wrap/i });
  if (/unwind/i.test(c.failedProperty)) f.push({ label: "a loop running past its bound", words: /loop|iteration|bound|terminat/i });
  return f;
}

/** A note for the UI when no feature of the failing input appears in the model's list. */
export function edgeCaseGap(c: Counterexample, considered: string[]): string | undefined {
  const feats = inputFeatures(c);
  if (feats.length === 0) return undefined;
  const text = considered.join(" | ");
  const missing = feats.filter((ft) => !ft.words.test(text));
  if (missing.length < feats.length) return undefined; // at least one feature was considered
  return `The model did not list this input class: ${missing.map((m) => m.label).join(", ")}.`;
}
