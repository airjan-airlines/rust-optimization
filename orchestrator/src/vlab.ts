// Runs `vlab <subcommand>` as a subprocess. vlab prints one JSON object on stdout and
// streams tool output on stderr, which we forward line by line (stage_log events).
import { spawn, execFileSync } from "node:child_process";
import fs from "node:fs";
import { TARGET, VLAB_BIN, VLAB_DIR } from "./paths.ts";

export class Aborted extends Error {
  constructor() {
    super("aborted");
  }
}

export function ensureVlab(): void {
  const src = fs.statSync(`${VLAB_DIR}/src`).mtimeMs;
  let stale = !fs.existsSync(VLAB_BIN);
  if (!stale) {
    const bin = fs.statSync(VLAB_BIN).mtimeMs;
    stale = fs.readdirSync(`${VLAB_DIR}/src`, { recursive: true }).some((f) => {
      const p = `${VLAB_DIR}/src/${f}`;
      return fs.statSync(p).isFile() && fs.statSync(p).mtimeMs > bin;
    }) || src > bin;
  }
  if (stale) {
    console.error("[vlab] building release binary...");
    execFileSync("cargo", ["build", "--release", "-q"], { cwd: VLAB_DIR, stdio: "inherit" });
  }
}

export type VlabOpts = {
  onLog?: (line: string) => void;
  signal?: AbortSignal;
  timeoutMs?: number;
  /** Cargo target dir. Concurrent runs need separate ones: cargo writes final binaries to a
   *  fixed path (target/<profile>/<bin>), so a shared dir lets one run execute another's. */
  targetDir?: string;
};

export function vlab<T = any>(args: string[], opts: VlabOpts = {}): Promise<T> {
  return new Promise((resolve, reject) => {
    if (opts.signal?.aborted) return reject(new Aborted());
    const child = spawn(VLAB_BIN, args, {
      env: { ...process.env, CARGO_TARGET_DIR: opts.targetDir ?? TARGET },
      stdio: ["ignore", "pipe", "pipe"],
      detached: true, // own process group: abort kills cargo/kani/cbmc too
    });
    let out = "";
    let errBuf = "";
    let killedFor: "abort" | "timeout" | null = null;
    const kill = (why: "abort" | "timeout") => {
      killedFor = why;
      try {
        process.kill(-child.pid!, "SIGKILL");
      } catch {}
    };
    const onAbort = () => kill("abort");
    opts.signal?.addEventListener("abort", onAbort);
    const timer = opts.timeoutMs ? setTimeout(() => kill("timeout"), opts.timeoutMs) : null;
    child.stdout.on("data", (d) => (out += d));
    child.stderr.on("data", (d) => {
      errBuf += d.toString();
      let i;
      while ((i = errBuf.indexOf("\n")) >= 0) {
        const line = errBuf.slice(0, i);
        errBuf = errBuf.slice(i + 1);
        opts.onLog?.(line);
      }
    });
    child.on("close", (code) => {
      if (timer) clearTimeout(timer);
      opts.signal?.removeEventListener("abort", onAbort);
      if (errBuf) opts.onLog?.(errBuf);
      if (killedFor === "abort") return reject(new Aborted());
      if (killedFor === "timeout") return reject(new Error(`vlab ${args[0]} exceeded ${opts.timeoutMs} ms`));
      try {
        const v = JSON.parse(out.trim().split("\n").pop() || "");
        if (code !== 0 || v.internalError) return reject(new Error(`vlab ${args[0]}: ${v.internalError ?? `exit ${code}`}`));
        resolve(v as T);
      } catch {
        reject(new Error(`vlab ${args[0]} printed no JSON (exit ${code}): ${out.slice(0, 500)}`));
      }
    });
  });
}

export function kaniVersions(): { kani: string; cbmc: string } {
  try {
    const s = execFileSync("cargo", ["kani", "--version"], { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });
    const kani = /Kani Rust Verifier ([\d.]+)/.exec(s)?.[1] ?? "unknown";
    const cbmc = /CBMC ([\d.]+)/.exec(s)?.[1] ?? "unknown";
    return { kani, cbmc };
  } catch {
    return { kani: "not installed", cbmc: "unknown" };
  }
}
