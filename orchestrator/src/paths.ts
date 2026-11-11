import { fileURLToPath } from "node:url";
import path from "node:path";

export const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
export const CORPUS = path.join(ROOT, "corpus");
export const RUNS = path.join(ROOT, "runs");
export const WORK = path.join(ROOT, "work", "runs");
/** One shared cargo target dir: dependencies compile once across runs. */
export const TARGET = path.join(ROOT, "work", ".vlab-target");
export const VLAB_DIR = path.join(ROOT, "rust", "vlab");
export const VLAB_BIN = path.join(VLAB_DIR, "target", "release", "vlab");
