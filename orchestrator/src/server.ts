// HTTP API + Server-Sent Events. The orchestrator is the only component that talks to the
// UI, the LLM and the sandbox.
import http from "node:http";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import type { Event, RunOptions, Versions } from "../../shared/events.ts";
import { listCorpus } from "./corpus.ts";
import { makeProposer } from "./proposers/index.ts";
import { Run } from "./run.ts";
import { newRunId, Store } from "./store.ts";
import { vlab } from "./vlab.ts";
import { ROOT } from "./paths.ts";

export type ServerConfig = { port: number; defaults: RunOptions; kani: { kani: string; cbmc: string } };

function body(req: http.IncomingMessage): Promise<any> {
  return new Promise((res, rej) => {
    let s = "";
    req.on("data", (d) => (s += d));
    req.on("end", () => {
      try {
        res(s ? JSON.parse(s) : {});
      } catch (e) {
        rej(e);
      }
    });
  });
}

function send(res: http.ServerResponse, code: number, v: unknown) {
  res.writeHead(code, { "content-type": "application/json", "access-control-allow-origin": "*" });
  res.end(JSON.stringify(v));
}

let checkSeq = 0;

export async function startRun(store: Store, cfg: ServerConfig, source: string, corpusId: string | undefined, overrides: Partial<RunOptions>, onEvent?: (e: Event) => void) {
  const opts: RunOptions = { ...cfg.defaults, ...overrides };
  // A proposer that cannot be built (no API key, no corpus case for scripted) fails at the
  // LLM stage, so the contract check and setup proofs still run and report.
  const proposer = await makeProposer(opts, corpusId).catch((e: Error) => ({
    name: opts.proposer,
    model: opts.model ?? "unavailable",
    propose: async () => {
      throw e;
    },
  }));
  const versions: Versions = { ...cfg.kani, model: proposer.model, proposer: proposer.name };
  const id = newRunId(corpusId ?? "paste");
  const log = store.create(id);
  const run = new Run(id, source, opts, proposer, versions, (e) => {
    log.push(e);
    onEvent?.(e);
  }, corpusId);
  log.run = run;
  const done = run.start();
  return { id, run, done };
}

export function serve(cfg: ServerConfig) {
  const store = new Store();
  const webDist = path.join(ROOT, "web", "dist");
  const server = http.createServer(async (req, res) => {
    const url = new URL(req.url ?? "/", "http://x");
    const p = url.pathname;
    try {
      if (req.method === "OPTIONS") {
        res.writeHead(204, { "access-control-allow-origin": "*", "access-control-allow-headers": "content-type", "access-control-allow-methods": "GET,POST" });
        return res.end();
      }
      if (p === "/api/config" && req.method === "GET") {
        return send(res, 200, { defaults: cfg.defaults, versions: cfg.kani });
      }
      if (p === "/api/corpus" && req.method === "GET") return send(res, 200, listCorpus());
      if (p === "/api/check" && req.method === "POST") {
        const { source } = await body(req);
        const f = path.join(os.tmpdir(), `vlab-check-${process.pid}-${checkSeq++ % 8}.rs`);
        fs.writeFileSync(f, String(source ?? ""));
        return send(res, 200, await vlab(["check", "--paste", f]));
      }
      if (p === "/api/runs" && req.method === "GET") return send(res, 200, store.list());
      if (p === "/api/runs" && req.method === "POST") {
        const { source, corpusId, options } = await body(req);
        const { id } = await startRun(store, cfg, String(source), corpusId || undefined, options ?? {});
        return send(res, 200, { runId: id });
      }
      let m = /^\/api\/runs\/([\w.-]+)\/events$/.exec(p);
      if (m && req.method === "GET") {
        const log = store.get(m[1]);
        if (!log) return send(res, 404, { error: "no such run" });
        res.writeHead(200, { "content-type": "text/event-stream", "cache-control": "no-cache", connection: "keep-alive", "access-control-allow-origin": "*" });
        const write = (e: Event) => res.write(`data: ${JSON.stringify(e)}\n\n`);
        for (const e of log.events) write(e);
        if (log.done) {
          res.write("event: end\ndata: {}\n\n");
          return res.end();
        }
        const unsub = log.subscribe((e) => {
          write(e);
          if (e.t === "run_finished") {
            res.write("event: end\ndata: {}\n\n");
            res.end();
          }
        });
        const ka = setInterval(() => res.write(": keep-alive\n\n"), 15000);
        req.on("close", () => (unsub(), clearInterval(ka)));
        return;
      }
      m = /^\/api\/runs\/([\w.-]+)\/stop$/.exec(p);
      if (m && req.method === "POST") {
        const log = store.get(m[1]);
        log?.run?.stop();
        return send(res, 200, { ok: !!log?.run });
      }
      m = /^\/api\/runs\/([\w.-]+)\.jsonl$/.exec(p);
      if (m && req.method === "GET") {
        const log = store.get(m[1]);
        if (!log) return send(res, 404, { error: "no such run" });
        res.writeHead(200, { "content-type": "application/x-ndjson", "content-disposition": `attachment; filename="${m[1]}.jsonl"` });
        return res.end(log.events.map((e) => JSON.stringify(e)).join("\n") + "\n");
      }
      // Static UI (phase 5 build output), SPA fallback.
      if (req.method === "GET" && fs.existsSync(webDist)) {
        const f = path.join(webDist, path.normalize(p).replace(/^(\.\.[/\\])+/, ""));
        const file = fs.existsSync(f) && fs.statSync(f).isFile() ? f : path.join(webDist, "index.html");
        const ext = path.extname(file);
        const types: Record<string, string> = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css", ".svg": "image/svg+xml", ".json": "application/json" };
        res.writeHead(200, { "content-type": types[ext] ?? "application/octet-stream" });
        return fs.createReadStream(file).pipe(res);
      }
      send(res, 404, { error: "not found" });
    } catch (e) {
      send(res, 500, { error: String((e as Error).message ?? e) });
    }
  });
  server.on("error", (e: NodeJS.ErrnoException) => {
    if (e.code !== "EADDRINUSE") throw e;
    console.error(`[orchestrator] port ${cfg.port} is already in use (another server running?). Pass --port <n> to use a different one.`);
    process.exit(1);
  });
  server.listen(cfg.port, () => console.error(`[orchestrator] listening on http://localhost:${cfg.port}`));
  return { server, store };
}
