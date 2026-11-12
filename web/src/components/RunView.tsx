import { ArrowDownToLine, Download, FileWarning, ShieldCheck, Workflow } from "lucide-react";
import { useEffect, useRef, useState } from "react";
import type { Counterexample, KaniDetail } from "../../../shared/events.ts";
import { api } from "../api";
import { fnStatus, isLive, type RunState, type StepStatus } from "../state/reducer";
import { AttemptCard } from "./AttemptCard";
import { CounterexamplePanel, KaniPanel } from "./panels";
import { Badge, cx, fmtMs, fmtNs, StatusIcon } from "./ui";

export function RunView({ run }: { run: RunState }) {
  const live = isLive(run);
  const endRef = useRef<HTMLDivElement>(null);
  const [follow, setFollow] = useState(true);

  // Auto-scroll while live, unless the viewer scrolled up.
  useEffect(() => {
    const onScroll = () => {
      const nearBottom = window.innerHeight + window.scrollY > document.body.scrollHeight - 160;
      setFollow(nearBottom);
    };
    window.addEventListener("scroll", onScroll, { passive: true });
    return () => window.removeEventListener("scroll", onScroll);
  }, []);
  useEffect(() => {
    if (live && follow) endRef.current?.scrollIntoView({ behavior: "smooth", block: "end" });
  }, [run.lastTs, live, follow]);

  // For each attempt: the counterexample from the attempt before it, if any.
  const cexBefore = (n: number): { n: number; c: Counterexample } | undefined => {
    const prev = run.attempts.find((x) => x.n === n - 1);
    if (!prev) return undefined;
    for (const s of Object.values(prev.steps)) {
      const d = s.detail;
      if (d?.kind === "kani" && d.counterexample) return { n: prev.n, c: d.counterexample };
      if (d?.kind === "proptest" && d.counterexample) return { n: prev.n, c: d.counterexample };
    }
    return undefined;
  };

  return (
    <div className="mx-auto grid max-w-[1500px] grid-cols-1 gap-5 px-6 py-5 lg:grid-cols-[260px_minmax(0,1fr)]">
      <div className="lg:col-span-2">
        <SetupStrip run={run} />
      </div>
      <aside className="lg:sticky lg:top-[72px] lg:self-start">
        <LeftRail run={run} />
      </aside>
      <main className="flex min-w-0 flex-col gap-5 pb-24">
        <SetupFailure run={run} />
        {run.attempts.map((a, i) => (
          <AttemptCard key={a.n} a={a} run={run} isLatest={i === run.attempts.length - 1} prevCex={cexBefore(a.n)} />
        ))}
        {run.summary && <Summary run={run} />}
        <div ref={endRef} />
        {live && !follow && (
          <button onClick={() => setFollow(true)} className="fixed bottom-6 right-6 z-30 flex items-center gap-2 rounded-full border border-line-2 bg-panel-2 px-4 py-2 text-xs font-medium text-ink shadow-xl">
            <ArrowDownToLine size={14} /> Follow live
          </button>
        )}
      </main>
    </div>
  );
}

function SetupStrip({ run }: { run: RunState }) {
  const contract: StepStatus = !run.contract ? "running" : run.contract.ok ? "ok" : "fail";
  const ws: StepStatus = !run.contract?.ok ? (run.contract ? "skipped" : "pending") : !run.workspace ? "running" : run.workspace.ok ? "ok" : "fail";
  const sanity: StepStatus = run.setup?.status ?? (run.workspace?.ok ? "running" : run.contract && !run.contract.ok ? "skipped" : "pending");
  const items: { label: string; s: StepStatus; note?: string }[] = [
    { label: "Contract check", s: contract, note: run.contract?.ok ? `${run.contract.entries.length} pub fn` : run.contract ? `${run.contract.violations.length} violations` : undefined },
    { label: "Workspace generated", s: ws, note: ws === "ok" ? "harnesses, tests, bench" : undefined },
    {
      label: "Reference proved panic-free",
      s: sanity,
      note:
        run.setup?.status === "ok"
          ? `${run.setup.refSanity.length} harnesses · ${fmtMs(run.setup.refSanity.reduce((x, d) => x + d.solveMs, 0))}`
          : run.setup?.running
            ? `proving ${run.setup.running}…`
            : undefined,
    },
  ];
  return (
    <div className="panel flex flex-wrap items-center gap-x-8 gap-y-2 px-5 py-3">
      <span className="font-mono text-[10.5px] tracking-[0.14em] text-ink-3">SETUP</span>
      {items.map((it) => (
        <div key={it.label} className="flex items-center gap-2">
          <StatusIcon s={it.s} />
          <span className={cx("text-[13px] font-medium", it.s === "pending" || it.s === "skipped" ? "text-ink-3" : "text-ink")}>{it.label}</span>
          {it.note && <span className="text-xs text-ink-3">{it.note}</span>}
        </div>
      ))}
      {run.options && (
        <div className="ml-auto flex items-center gap-1.5 text-xs text-ink-3">
          <Workflow size={13} />
          {run.options.style === "bold" && run.options.proposer !== "scripted" && <Badge tone="warn" className="mr-1 text-[10.5px]">bold prompt</Badge>}
          budget {run.options.maxAttempts} · plateau {run.options.plateau || "off"} · gain ≥ {run.options.minGainPct}%
        </div>
      )}
    </div>
  );
}

function SetupFailure({ run }: { run: RunState }) {
  if (run.contract && !run.contract.ok) {
    return (
      <div className="panel overflow-hidden">
        <div className="flex items-center gap-2 border-b border-cex/25 bg-cex-bg px-5 py-3 text-sm font-semibold text-cex">
          <FileWarning size={16} /> The paste violates the input contract; the model was not called.
        </div>
        <div className="flex flex-col gap-1.5 px-5 py-4">
          {run.contract.violations.map((v, i) => (
            <div key={i} className="text-[13px]"><span className="font-mono text-cex">[{v.rule}] line {v.line}</span> <span className="text-ink-2">{v.msg}</span></div>
          ))}
        </div>
      </div>
    );
  }
  const bad = run.setup?.status === "fail" ? run.setup.refSanity.find((d) => d.verdict !== "proved") : undefined;
  if (!bad) return null;
  return (
    <div className="panel flex flex-col gap-4 overflow-hidden p-5">
      <div className="flex items-center gap-2 text-sm font-semibold text-cex">
        <FileWarning size={16} /> The reference itself fails verification for `{bad.fn}`. Fix it before optimizing: after setup, every failure must be the candidate's fault.
      </div>
      {bad.counterexample && <CounterexamplePanel c={{ ...bad.counterexample, got: bad.counterexample.expected, expected: "no panic, no overflow, loops within @unwind" }} source="kani" />}
      <KaniPanel d={bad as KaniDetail} fn={bad.fn} />
    </div>
  );
}

function LeftRail({ run }: { run: RunState }) {
  const entries = run.contract?.entries ?? [];
  const label: Record<string, { t: string; tone: "proof" | "cex" | "warn" | "muted" | "info" }> = {
    proved: { t: "proved", tone: "proof" },
    regressed: { t: "regressed", tone: "warn" },
    failed: { t: "failed", tone: "cex" },
    running: { t: "checking", tone: "info" },
    waiting: { t: "waiting", tone: "muted" },
    kept: { t: "reference kept", tone: "muted" },
  };
  return (
    <div className="panel">
      <div className="border-b border-line px-4 py-3 font-mono text-[10.5px] tracking-[0.14em] text-ink-3">ENTRY POINTS</div>
      <div className="flex flex-col p-2">
        {entries.map((e) => {
          const st = fnStatus(run, e.name);
          const best = run.best[e.name];
          return (
            <div key={e.name} className="rounded-lg px-2.5 py-2 hover:bg-panel-2">
              <div className="flex items-center gap-2">
                <span className="truncate font-mono text-[12.5px] text-ink">{e.name}</span>
                <Badge tone={label[st].tone} className="ml-auto text-[10.5px]">{label[st].t}</Badge>
              </div>
              <div className="mt-1 flex items-center gap-2 text-[11px] text-ink-3">
                {best ? (
                  <span className="tabular font-mono text-proof">×{best.speedup.toFixed(2)} <span className="text-ink-3">at #{best.attempt}</span></span>
                ) : (
                  <span>{st === "kept" ? "no faster version proved" : "no accepted change yet"}</span>
                )}
              </div>
            </div>
          );
        })}
        {!entries.length && <div className="px-2 py-3 text-xs text-ink-3">Checking contract…</div>}
      </div>
    </div>
  );
}

function Summary({ run }: { run: RunState }) {
  const s = run.summary!;
  const tone = s.outcome === "improved" ? "proof" : s.outcome === "no_improvement" || s.outcome === "stopped" ? "warn" : "cex";
  const headline: Record<string, string> = {
    improved: "Faster, and proved equivalent",
    no_improvement: "No proved improvement this run",
    setup_failed: "Setup failed",
    contract_failed: "Contract check failed",
    stopped: "Stopped",
    error: "Run error",
  };
  return (
    <section className="panel animate-slide-in overflow-hidden">
      <header className={cx("flex items-center gap-3 px-5 py-4", tone === "proof" ? "bg-proof-bg" : tone === "warn" ? "bg-warn-bg" : "bg-cex-bg")}>
        <ShieldCheck size={22} className={tone === "proof" ? "text-proof" : tone === "warn" ? "text-warn" : "text-cex"} />
        <div>
          <div className="text-base font-bold tracking-tight">{headline[s.outcome]}</div>
          <div className="text-xs text-ink-2">{s.reason} · {fmtMs(s.durationMs)}</div>
        </div>
        <a href={api.exportUrl(run.runId!)} className="ml-auto flex items-center gap-1.5 rounded-lg border border-line-2 bg-panel px-3 py-1.5 text-xs font-medium text-ink hover:border-ink-3">
          <Download size={13} /> Export JSONL
        </a>
      </header>
      {s.perFn.length > 0 && (
        <div className="overflow-x-auto">
          <table className="tabular w-full text-[13px]">
            <thead>
              <tr className="border-b border-line text-left text-[11px] uppercase tracking-wider text-ink-3">
                <th className="px-5 py-2.5 font-medium">Function</th>
                <th className="px-3 py-2.5 text-right font-medium">Reference</th>
                <th className="px-3 py-2.5 text-right font-medium">Final</th>
                <th className="px-3 py-2.5 text-right font-medium">Speedup</th>
                <th className="px-3 py-2.5 text-right font-medium">Proof time</th>
                <th className="px-5 py-2.5 text-right font-medium">Status</th>
              </tr>
            </thead>
            <tbody>
              {s.perFn.map((f) => (
                <tr key={f.fn} className="border-b border-line/60 last:border-0">
                  <td className="px-5 py-2.5 font-mono text-ink">{f.fn}</td>
                  <td className="px-3 py-2.5 text-right font-mono text-ink-2">{fmtNs(f.refNs)}</td>
                  <td className="px-3 py-2.5 text-right font-mono text-ink">{fmtNs(f.finalNs)}</td>
                  <td className={cx("px-3 py-2.5 text-right font-mono font-semibold", f.changed !== false && (f.speedup ?? 1) > 1.001 ? "text-proof" : "text-ink-3")}>
                    {f.changed === false ? "unchanged" : f.speedup ? `×${f.speedup.toFixed(2)}` : "–"}
                  </td>
                  <td className="px-3 py-2.5 text-right font-mono text-ink-2">{f.evidence === "tested_only" ? <span className="text-warn">tested only</span> : f.proofMs ? fmtMs(f.proofMs) : "–"}</td>
                  <td className="px-5 py-2.5 text-right">{f.changed === false ? <Badge tone="muted">reference kept</Badge> : <Badge tone="proof">proved</Badge>}</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      )}
      <div className="flex flex-wrap gap-6 border-t border-line px-5 py-3 text-xs text-ink-2">
        <span><b className="tabular text-ink">{s.attempts}</b> attempts</span>
        <span><b className="tabular text-proof">{s.accepted}</b> accepted</span>
        <span><b className="tabular text-cex">{s.counterexamplesCaught}</b> counterexamples caught</span>
        {run.versions && <span className="ml-auto text-ink-3">{run.versions.model} · Kani {run.versions.kani} · CBMC {run.versions.cbmc}</span>}
      </div>
    </section>
  );
}
