import { DiffEditor } from "@monaco-editor/react";
import { ArrowDown, Brain, ChevronRight, CornerDownRight, GitCompare, Lightbulb, RotateCcw, ShieldCheck, Trophy, TrendingDown, XOctagon } from "lucide-react";
import { useEffect, useMemo, useState } from "react";
import type { BenchFn, Counterexample, KaniDetail, Stage } from "../../../shared/events.ts";
import { logKey, stepKey, type AttemptState, type RunState, type Step } from "../state/reducer";
import { BenchPanel, CounterexamplePanel, KaniPanel } from "./panels";
import { Badge, cx, fmtMs, Segmented, StatusIcon, Voice } from "./ui";

const STAGE_LABEL: Record<Stage, string> = {
  llm: "Model proposal",
  guard: "Guardrails",
  compile: "Compile",
  proptest: "Property tests",
  bench: "Benchmark",
  kani: "Kani proof",
  verus: "Verus proof (all inputs)",
  lift: "Lifting the reference",
};

const unheader = (s: string) => s.replace(/^use vstd::prelude::\*; use crate::types::\*; (use crate::vref::\*; )?/, "").replace(/^use crate::types::\*; /, "");

function verdictBadge(a: AttemptState) {
  const d = a.decision;
  if (!d) return <Badge tone="info"><span className="pulse-dot h-1.5 w-1.5 rounded-full bg-info" />running</Badge>;
  switch (d.action) {
    case "accept":
      return <Badge tone="proof"><Trophy size={12} />accepted · proved</Badge>;
    case "reject_slower":
      return <Badge tone="warn"><TrendingDown size={12} />not faster</Badge>;
    case "retry":
      return d.failedStage === "kani" || d.failedStage === "proptest" || d.failedStage === "verus" ? <Badge tone="cex"><XOctagon size={12} />counterexample</Badge> : <Badge tone="cex"><XOctagon size={12} />{d.failedStage ? `failed: ${STAGE_LABEL[d.failedStage].toLowerCase()}` : "retry"}</Badge>;
    default:
      return <Badge tone="muted">{d.action}</Badge>;
  }
}

export function AttemptCard({ a, run, isLatest, prevCex }: { a: AttemptState; run: RunState; isLatest: boolean; prevCex?: { n: number; c: Counterexample } }) {
  const p = a.proposal;
  const entries = run.contract?.entries ?? [];
  const [showDiff, setShowDiff] = useState(isLatest);
  useEffect(() => {
    if (isLatest) setShowDiff(true);
  }, [isLatest]);

  const kaniSteps = entries.map((e) => a.steps[stepKey("kani", e.name)]).filter((s): s is Step => !!s?.detail);
  const failedKani = kaniSteps.find((s) => s.status === "fail");
  const ptFail = entries.map((e) => a.steps[stepKey("proptest", e.name)]).find((s) => s?.status === "fail" && s.detail?.kind === "proptest" && s.detail.counterexample);
  const cex: { c: Counterexample; source: "kani" | "proptest" } | null = failedKani && (failedKani.detail as KaniDetail).counterexample
    ? { c: (failedKani.detail as KaniDetail).counterexample!, source: "kani" }
    : ptFail?.detail?.kind === "proptest" && ptFail.detail.counterexample
      ? { c: ptFail.detail.counterexample, source: "proptest" }
      : null;
  const benchRows: BenchFn[] = entries.flatMap((e) => {
    const s = a.steps[stepKey("bench", e.name)];
    return s?.detail?.kind === "bench" ? s.detail.perFn : [];
  });

  return (
    <article className="panel animate-slide-in overflow-hidden">
      {/* 1. Header */}
      <header className="flex items-center gap-3 border-b border-line bg-panel-2/60 px-5 py-3.5">
        <span className="tabular flex h-7 w-7 shrink-0 items-center justify-center rounded-lg bg-bg font-mono text-xs font-semibold text-ink-2">{a.n}</span>
        <div className="min-w-0 flex-1">
          <div className="truncate text-[15px] font-semibold tracking-tight">{p?.strategy ?? (a.thinking ? "Model is thinking…" : "Waiting for the model…")}</div>
        </div>
        {p && <Badge tone="model">confidence: {p.confidence}</Badge>}
        {verdictBadge(a)}
      </header>

      {/* 2. Reasoning (model voice) */}
      <Voice who="model" title="Reasoning" right={<ThinkingToggle text={a.thinking} live={!p} />}>
        {!p && <ThinkingLive text={a.thinking} />}
        {p && (
          <div className="flex flex-col gap-3 text-[13.5px] leading-6 text-ink-2">
            {p.response_to_feedback && prevCex && (
              <div className="flex gap-2 rounded-lg border border-line-2 bg-model-bg px-3 py-2">
                <CornerDownRight size={15} className="mt-1 shrink-0 text-model" />
                <div>
                  <div className="text-[11px] font-medium text-ink-3">Answering the counterexample from attempt {prevCex.n} · <span className="font-mono">{prevCex.c.input.slice(0, 60)}{prevCex.c.input.length > 60 ? "…" : ""}</span></div>
                  <div className="text-ink">{p.response_to_feedback}</div>
                </div>
              </div>
            )}
            {p.response_to_feedback && !prevCex && a.n > 1 && (
              <div className="flex gap-2 text-ink-2"><RotateCcw size={14} className="mt-1 shrink-0 text-model" /><span>{p.response_to_feedback}</span></div>
            )}
            <div className="flex gap-2"><Lightbulb size={14} className="mt-1 shrink-0 text-model" /><span>{p.observation}</span></div>
            {p.changes.length > 0 && (
              <ul className="ml-6 list-disc space-y-0.5 marker:text-ink-3">
                {p.changes.map((c, i) => <li key={i}>{c}</li>)}
              </ul>
            )}
            {p.edge_cases_considered.length > 0 && (
              <div className="flex flex-wrap items-center gap-1.5">
                <span className="mr-1 text-[11px] font-medium text-ink-3">Edge cases considered</span>
                {p.edge_cases_considered.map((e, i) => <span key={i} className="chip border border-line bg-bg text-[11.5px] text-ink-2">{e}</span>)}
              </div>
            )}
          </div>
        )}
      </Voice>

      {/* 3. Diff */}
      {p && (
        <div className="border-t border-line">
          <button onClick={() => setShowDiff((x) => !x)} className="flex w-full items-center gap-2 px-5 py-2.5 text-left text-xs font-medium text-ink-2 hover:text-ink">
            <ChevronRight size={14} className={cx("transition-transform", showDiff && "rotate-90")} />
            <GitCompare size={14} />
            Code diff
          </button>
          {showDiff && <CodeDiff reference={run.source} prev={a.prevCode ?? run.source} code={p.code} />}
        </div>
      )}

      {/* 4. Pipeline stepper (verifier voice) */}
      {Object.keys(a.steps).length > 0 && (
        <Voice who="verifier" title="Pipeline" className="border-t border-line">
          <Pipeline a={a} run={run} />
        </Voice>
      )}

      {/* 5–7. Kani, counterexample, benchmark */}
      {(cex || kaniSteps.length > 0 || benchRows.length > 0) && (
        <div className="flex flex-col gap-4 border-t border-line px-5 py-4">
          {cex && <CounterexamplePanel c={cex.c} source={cex.source} gap={a.decision?.edgeCaseGap} />}
          {failedKani && <KaniPanel d={failedKani.detail as KaniDetail} fn={failedKani.fn} />}
          {!failedKani && kaniSteps.length > 0 && <KaniSummary steps={kaniSteps} total={entries.length} />}
          {benchRows.length > 0 && (
            <details open={a.decision?.action === "reject_slower" || a.decision?.action === "accept" || !a.decision} className="group rounded-xl border border-line bg-bg/40 px-4 py-3">
              <summary className="flex cursor-pointer list-none items-center gap-2 text-xs font-medium text-ink-2">
                <ChevronRight size={14} className="transition-transform group-open:rotate-90" />
                Benchmark vs current best
              </summary>
              <div className="mt-3"><BenchPanel rows={benchRows} /></div>
            </details>
          )}
        </div>
      )}

      {/* 8. Decision */}
      {a.decision && <DecisionBanner a={a} />}
    </article>
  );
}

function ThinkingToggle({ text, live }: { text: string; live: boolean }) {
  const [open, setOpen] = useState(false);
  if (!text || live) return null;
  return (
    <>
      <button onClick={() => setOpen((x) => !x)} className="flex items-center gap-1 text-[11px] text-ink-3 hover:text-ink-2">
        <Brain size={12} /> {open ? "hide" : "show"} streamed thinking
      </button>
      {open && (
        <div className="fixed inset-0 z-40 flex items-center justify-center bg-black/60 p-8" onClick={() => setOpen(false)}>
          <div className="panel max-h-[80vh] max-w-3xl overflow-y-auto whitespace-pre-wrap p-6 text-[13px] leading-6 text-ink-2" onClick={(e) => e.stopPropagation()}>
            {text}
          </div>
        </div>
      )}
    </>
  );
}

function ThinkingLive({ text }: { text: string }) {
  return (
    <div className="relative max-h-56 overflow-hidden rounded-lg border border-line bg-model-bg px-4 py-3">
      <div className="flex flex-col-reverse">
        <div className="whitespace-pre-wrap text-[13px] leading-6 text-ink-2">
          {text || <span className="text-ink-3">Waiting for the model's first tokens…</span>}
          <span className="pulse-dot ml-0.5 inline-block h-3.5 w-1.5 translate-y-0.5 bg-model" />
        </div>
      </div>
    </div>
  );
}

function CodeDiff({ reference, prev, code }: { reference: string; prev: string; code: string }) {
  const [vs, setVs] = useState<"ref" | "prev">("ref");
  const original = unheader(vs === "ref" ? reference : prev);
  const lines = Math.max(original.split("\n").length, code.split("\n").length);
  const height = Math.min(560, Math.max(160, lines * 19 + 24));
  return (
    <div className="px-5 pb-4">
      <div className="mb-2 flex items-center gap-3">
        <Segmented value={vs} onChange={setVs} options={[{ value: "ref", label: "vs reference" }, { value: "prev", label: "vs previous attempt" }]} />
      </div>
      <div className="overflow-hidden rounded-lg border border-line" style={{ height }}>
        <DiffEditor
          language="rust"
          theme="vlab"
          original={original}
          modified={code}
          options={{
            readOnly: true,
            renderSideBySide: true,
            fontFamily: "JetBrains Mono Variable",
            fontSize: 12,
            lineHeight: 19,
            minimap: { enabled: false },
            scrollBeyondLastLine: false,
            renderOverviewRuler: false,
            hideUnchangedRegions: { enabled: true, contextLineCount: 3, minimumLineCount: 4 },
            automaticLayout: true,
          }}
        />
      </div>
    </div>
  );
}

function Pipeline({ a, run }: { a: AttemptState; run: RunState }) {
  const entries = run.contract?.entries ?? [];
  const rows: { stage: Stage; fn?: string }[] = [
    { stage: "guard" },
    { stage: "compile" },
    ...(["proptest", "bench", "kani"] as Stage[]).flatMap((stage) => entries.map((e) => ({ stage, fn: e.name }))),
    { stage: "verus" },
  ];
  const verusMode = !!a.steps[stepKey("verus")] || run.options?.prover === "verus";
  const [open, setOpen] = useState<string | null>(null);
  const failedAt = a.decision?.failedStage;
  return (
    <div className="flex flex-col">
      {(["guard", "compile", "proptest", "bench", verusMode ? "verus" : "kani"] as Stage[]).map((stage) => {
        const group = rows.filter((r) => r.stage === stage);
        const steps = group.map((r) => a.steps[stepKey(r.stage, r.fn)]);
        const anyRun = steps.some(Boolean);
        const status = !anyRun
          ? a.decision ? "skipped" : "pending"
          : steps.some((s) => s?.status === "fail") ? "fail"
          : steps.some((s) => s?.status === "running") ? "running"
          : steps.every((s) => s?.status === "ok") ? "ok"
          : a.decision ? "skipped" : "running";
        const ms = Math.max(0, ...steps.map((s) => s?.ms ?? 0));
        const perFn = group[0].fn !== undefined && entries.length > 0;
        return (
          <div key={stage} className={cx("border-l-2 pl-4", status === "fail" ? "border-cex" : status === "ok" ? "border-proof/50" : status === "running" ? "border-info" : "border-line")}>
            <div className="flex items-center gap-2.5 py-1.5">
              <StatusIcon s={status} />
              <span className={cx("text-[13px] font-medium", status === "skipped" || status === "pending" ? "text-ink-3" : "text-ink")}>{STAGE_LABEL[stage]}</span>
              {stage === "verus" && <StepNote s={steps[0]} />}
              {stage === "proptest" && steps.find(Boolean)?.detail?.kind === "proptest" && <span className="text-[11px] text-ink-3">{(steps.find(Boolean)!.detail as { cases: number }).cases.toLocaleString()} cases</span>}
              {!perFn && anyRun && (
                <button onClick={() => setOpen(open === stage ? null : stage)} className="text-[11px] text-ink-3 hover:text-ink-2">{open === stage ? "hide log" : "log"}</button>
              )}
              {failedAt === stage && <Badge tone={status === "fail" ? "cex" : "warn"} className="text-[10.5px]">stopped here</Badge>}
              <span className="tabular ml-auto font-mono text-[11px] text-ink-3">{ms ? fmtMs(ms) : ""}</span>
            </div>
            {!perFn && open === stage && <LogView lines={run.logs[logKey(a.n, stage)] ?? []} detail={steps[0]?.detail} />}
            {perFn && anyRun && (
              <div className="mb-1 ml-1 flex flex-col">
                {group.map((r) => {
                  const s = a.steps[stepKey(r.stage, r.fn)];
                  const k = `${stage}:${r.fn}`;
                  return (
                    <div key={k}>
                      <button onClick={() => setOpen(open === k ? null : k)} className="flex w-full items-center gap-2.5 rounded-md px-2 py-1 text-left hover:bg-panel-2">
                        <StatusIcon s={s?.status ?? (a.decision ? "skipped" : "pending")} size={13} />
                        <span className="font-mono text-[12px] text-ink-2">{r.fn}</span>
                        <StepNote s={s} />
                        <span className="tabular ml-auto font-mono text-[11px] text-ink-3">{s?.ms !== undefined && s.status !== "running" ? fmtMs(s.ms) : s?.status === "running" ? <Elapsed since={s.startedAt} /> : ""}</span>
                      </button>
                      {open === k && <LogView lines={run.logs[logKey(a.n, r.stage, r.fn)] ?? run.logs[logKey(a.n, r.stage)] ?? []} detail={s?.detail} />}
                    </div>
                  );
                })}
              </div>
            )}
          </div>
        );
      })}
    </div>
  );
}

function StepNote({ s }: { s?: Step }) {
  if (!s?.detail) return null;
  const d = s.detail;
  if (d.kind === "kani") return <span className={cx("text-[11px]", d.verdict === "proved" ? "text-proof" : d.verdict === "counterexample" ? "text-cex" : "text-warn")}>{d.verdict} · {d.solver}</span>;
  if (d.kind === "verus")
    return (
      <span className={cx("text-[11px]", d.verdict === "proved" ? "text-proof" : "text-cex")}>
        {d.verdict} · {d.verified} verified{d.errors ? `, ${d.errors} errors` : ""}{d.failedFns.length ? ` (${d.failedFns.join(", ")})` : ""}{d.round ? ` · repair round ${d.round}` : ""}
      </span>
    );
  if (d.kind === "bench" && d.perFn[0]) {
    const r = d.perFn[0];
    if (r.changed === false) return <span className="text-[11px] text-ink-3">unchanged</span>;
    return <span className={cx("tabular text-[11px]", (r.gainPct ?? 0) >= 5 ? "text-proof" : (r.gainPct ?? 0) < -2 ? "text-cex" : "text-ink-3")}>{(r.gainPct ?? 0) > 0 ? "+" : ""}{r.gainPct}%</span>;
  }
  if (d.kind === "proptest" && d.counterexample) return <span className="truncate text-[11px] text-cex">differs on {d.counterexample.input}</span>;
  return null;
}

function Elapsed({ since }: { since?: number }) {
  const [now, setNow] = useState(Date.now());
  useEffect(() => {
    const t = setInterval(() => setNow(Date.now()), 500);
    return () => clearInterval(t);
  }, []);
  return <span className="text-info">{since ? fmtMs(now - since) : ""}</span>;
}

function LogView({ lines, detail }: { lines: string[]; detail?: Step["detail"] }) {
  const extra = useMemo(() => {
    if (!detail) return "";
    if (detail.kind === "guard") return detail.violations.map((v) => `line ${v.line} [${v.rule}] ${v.msg}`).join("\n");
    if (detail.kind === "compile") return detail.errors.map((e) => e.rendered || e.msg).join("\n");
    if (detail.kind === "llm") return detail.error ?? (detail.usage ? `usage: ${JSON.stringify(detail.usage)}` : "");
    return "";
  }, [detail]);
  const text = [extra, ...lines.slice(-400)].filter(Boolean).join("\n");
  return (
    <pre className="mb-2 ml-1 max-h-72 overflow-auto rounded-lg border border-line bg-bg px-3 py-2 font-mono text-[11px] leading-5 text-ink-3">
      {text || "(no output)"}
    </pre>
  );
}

function KaniSummary({ steps, total }: { steps: Step[]; total: number }) {
  const [open, setOpen] = useState<number | null>(null);
  const done = steps.filter((s) => s.status === "ok").length;
  const allProved = done === total;
  return (
    <div className={cx("overflow-hidden rounded-xl border", allProved ? "border-proof/30" : "border-line")}>
      <div className={cx("flex items-center gap-3 px-4 py-3", allProved ? "bg-proof-bg text-proof" : "bg-panel-2 text-ink-2")}>
        <ShieldCheck size={20} />
        <div className="text-[14px] font-bold tracking-tight">
          {allProved ? "PROVED for every input within the bounds" : `Proving… ${done}/${total} functions proved`}
        </div>
        <span className="tabular ml-auto font-mono text-xs opacity-80">{fmtMs(steps.reduce((x, s) => x + ((s.detail as KaniDetail).solveMs ?? 0), 0))} solver time</span>
      </div>
      <div className="flex flex-wrap gap-1.5 px-4 py-2.5">
        {steps.map((s, i) => (
          <button key={i} onClick={() => setOpen(open === i ? null : i)} className={cx("chip border font-mono text-[11.5px]", open === i ? "border-proof/60 bg-proof-bg text-proof" : "border-line bg-bg text-ink-2 hover:border-line-2")}>
            ✓ {s.fn} · {fmtMs((s.detail as KaniDetail).solveMs)}
          </button>
        ))}
      </div>
      {open !== null && steps[open] && <div className="px-4 pb-4"><KaniPanel d={steps[open].detail as KaniDetail} fn={steps[open].fn} /></div>}
    </div>
  );
}

function DecisionBanner({ a }: { a: AttemptState }) {
  const d = a.decision!;
  const tone = d.action === "accept" ? "proof" : d.action === "reject_slower" ? "warn" : "cex";
  const label = d.action === "accept" ? "Accepted as new best" : d.action === "reject_slower" ? "Rejected: not faster" : "Retry with feedback";
  return (
    <footer className={cx("border-t px-5 py-3.5", tone === "proof" ? "border-proof/30 bg-proof-bg/70" : tone === "warn" ? "border-warn/25 bg-warn-bg/60" : "border-cex/25 bg-cex-bg/60")}>
      <div className="flex items-start gap-3">
        <div className={cx("mt-0.5 text-[13px] font-bold", tone === "proof" ? "text-proof" : tone === "warn" ? "text-warn" : "text-cex")}>{label}</div>
        <div className="min-w-0 flex-1 text-[13px] leading-6 text-ink-2">{d.reason}</div>
      </div>
      {a.giveUp ? (
        <div className="mt-2 text-xs text-ink-3">■ {a.giveUp}</div>
      ) : (
        <div className="mt-1 flex items-center gap-1.5 text-[11px] text-ink-3"><ArrowDown size={12} /> {d.action === "accept" ? "next attempt must beat this" : "fed back to the model"}</div>
      )}
    </footer>
  );
}
