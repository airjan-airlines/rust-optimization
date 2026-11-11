import fs from "node:fs";
import path from "node:path";
import { CORPUS } from "./paths.ts";

export type CorpusCase = { id: string; reference: string; meta: Record<string, string>; good: number; bad: number };

function parseMeta(s: string): Record<string, string> {
  const m: Record<string, string> = {};
  for (const line of s.split("\n")) {
    const r = /^\s*(\w+)\s*=\s*(?:"([^"]*)"|([^#\s]+))/.exec(line);
    if (r) m[r[1]] = r[2] ?? r[3];
  }
  return m;
}

export function listCorpus(): CorpusCase[] {
  return fs
    .readdirSync(CORPUS)
    .filter((d) => !d.startsWith("_") && fs.existsSync(path.join(CORPUS, d, "reference.rs")))
    .sort()
    .map((id) => {
      const dir = path.join(CORPUS, id);
      const meta = fs.existsSync(path.join(dir, "meta.toml")) ? parseMeta(fs.readFileSync(path.join(dir, "meta.toml"), "utf8")) : {};
      const count = (d: string) => (fs.existsSync(path.join(dir, d)) ? fs.readdirSync(path.join(dir, d)).filter((f) => f.endsWith(".rs")).length : 0);
      return { id, reference: fs.readFileSync(path.join(dir, "reference.rs"), "utf8"), meta, good: count("known_good"), bad: count("known_bad") };
    });
}
