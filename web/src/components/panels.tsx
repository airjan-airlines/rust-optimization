// Verifier-voice panels: Kani checklist + banner, counterexample, benchmark bars.
import { AlertOctagon, CheckCircle2, Clock, ShieldAlert, Sparkles } from "lucide-react";
import type { BenchFn, Counterexample, KaniDetail } from "../../../shared/events.ts";
import { Badge, cx, fmtMs, fmtNs } from "./ui";

const CLASS_LABEL: Record<string, string> = {
  equivalence: "Equivalence assertion",
  overflow: "Overflow checks",
  bounds: "Bounds checks",
  unwind: "Unwinding assertions",
  cover: "Reachability (non-vacuous)",
  panic: "Panic freedom",
  division: "Division checks",
  other: "Other checks",
};
const CLASS_ORDER = ["equivalence", "overflow", "bounds", "division", "panic", "unwind", "cover", "other"];

export function KaniPanel({ d, fn }: { d: KaniDetail; fn?: string }) {
  const groups = new Map<string, { ok: number; fail: number; total: number }>();
  for (const c of d.checks) {
    const g = groups.get(c.class) ?? { ok: 0, fail: 0, total: 0 };
    g.total++;
    if (c.status === "FAILURE" || c.status === "UNSATISFIABLE") g.fail++;
    else if (c.status === "SUCCESS" || c.status === "SATISFIED") g.ok++;
    groups.set(c.class, g);
  }
  // The equivalence assertion always exists in an equivalence harness, even when it is
  // filtered out of `checks`; show it so the checklist reads as a proof of the right thing.
  if (!groups.has("equivalence") && d.harness.startsWith("equiv_")) groups.set("equivalence", { ok: d.verdict === "proved" ? 1 : 0, fail: d.verdict === "counterexample" ? 1 : 0, total: 1 });
  const proved = d.verdict === "proved";
  const tone = proved ? "proof" : d.verdict === "counterexample" ? "cex" : "warn";
  return (
    <div className={cx("overflow-hidden rounded-xl border", proved ? "border-proof/30" : d.verdict === "counterexample" ? "border-cex/30" : "border-warn/30")}>
      <div className="flex flex-wrap items-center gap-x-4 gap-y-1 bg-panel-2 px-4 py-2.5 text-xs text-ink-2">
        <span className="font-mono text-ink">{d.harness}</span>
        {fn && <span className="text-ink-3">for `{fn}`</span>}
        <span>
          solver <span className="font-mono text-ink">{d.solver}</span>
        </span>
        <span>
          solve <span className="tabular font-mono text-ink">{fmtMs(d.solveMs)}</span>
        </span>
        {d.unwind !== undefined && (
          <span>
            unwind <span className="font-mono text-ink">{d.unwind}</span>
          </span>
        )}
        {d.totals && (
          <span className="ml-auto tabular">
            {d.totals.checks - d.totals.failed}/{d.totals.checks} checks pass
          </span>
        )}
      </div>
      <div className="grid grid-cols-1 gap-x-6 gap-y-1.5 px-4 py-3 sm:grid-cols-2">
        {CLASS_ORDER.filter((c) => groups.has(c)).map((c) => {
          const g = groups.get(c)!;
          const fail = g.fail > 0;
          return (
            <div key={c} className="flex items-center gap-2 text-[13px]">
              {fail ? <AlertOctagon size={14} className="text-cex" /> : <CheckCircle2 size={14} className="text-proof" />}
              <span className={fail ? "text-cex" : "text-ink"}>{CLASS_LABEL[c] ?? c}</span>
              <span className="tabular ml-auto font-mono text-[11px] text-ink-3">
                {fail ? `${g.fail} failed` : `${g.total} ok`}
              </span>
            </div>
          );
        })}
      </div>
      <div
        className={cx(
          "flex items-center gap-3 px-4 py-3.5",
          proved ? "bg-proof-bg text-proof" : d.verdict === "counterexample" ? "bg-cex-bg text-cex" : "bg-warn-bg text-warn",
        )}
      >
        {proved ? <CheckCircle2 size={22} /> : d.verdict === "timeout" ? <Clock size={22} /> : <ShieldAlert size={22} />}
        <div>
          <div className="text-[15px] font-bold tracking-tight">
            {proved
              ? "PROVED for every input within the bounds"
              : d.verdict === "counterexample"
                ? "COUNTEREXAMPLE"
                : d.verdict === "timeout"
                  ? "TIMEOUT: not proved"
                  : d.verdict === "vacuous"
                    ? "VACUOUS: no input satisfies @requires"
                    : d.verdict === "skipped"
                      ? "NOT PROVED: property-tested only (proof out of reach at these bounds)"
                      : "VERIFICATION ERROR"}
          </div>
          {d.reason && !proved && <div className="mt-0.5 text-xs opacity-80">{d.reason.slice(0, 300)}</div>}
        </div>
        <Badge tone={tone} className="ml-auto">
          Kani
        </Badge>
      </div>
    </div>
  );
}

/** Byte-ish lists in the input render as hex chips; scalars render as values. */
function InputView({ input }: { input: string }) {
  const parts = [...input.matchAll(/(\w+) = (\[[^\]]*\]|[^,]+)(?:, |$)/g)];
  if (!parts.length) return <code className="font-mono text-sm">{input}</code>;
  return (
    <div className="flex flex-col gap-2">
      {parts.map(([, name, val]) => {
        const list = /^\[(.*)\]$/.exec(val.trim());
        const nums = list ? (list[1].trim() ? list[1].split(",").map((x) => x.trim()) : []) : null;
        const bytes = nums && nums.every((x) => /^\d+$/.test(x) && Number(x) < 256);
        return (
          <div key={name} className="flex items-start gap-3">
            <span className="mt-1 w-12 shrink-0 font-mono text-xs text-ink-3">{name}</span>
            {nums ? (
              <div className="flex flex-wrap gap-1">
                {nums.length === 0 && <span className="font-mono text-xs text-ink-3">[ ] (empty)</span>}
                {nums.map((x, i) => (
                  <span key={i} className="group relative flex flex-col items-center">
                    <span className="rounded-md border border-line-2 bg-bg px-1.5 py-0.5 font-mono text-[12px] text-ink" title={`index ${i}: ${x}`}>
                      {bytes ? Number(x).toString(16).padStart(2, "0") : x}
                    </span>
                    <span className="mt-0.5 font-mono text-[9px] text-ink-3">{i}</span>
                  </span>
                ))}
                <span className="ml-1 self-center text-[11px] text-ink-3">len {nums.length}{bytes ? " · hex" : ""}</span>
              </div>
            ) : (
              <span className="font-mono text-sm text-ink">{val}</span>
            )}
          </div>
        );
      })}
    </div>
  );
}

/** Split into tokens and highlight where `got` diverges from `expected`. */
function DiffText({ a, b, tone }: { a: string; b: string; tone: "proof" | "cex" }) {
  const ta = a.split(/(\W)/);
  const tb = b.split(/(\W)/);
  return (
    <code className="break-all font-mono text-[13px] leading-6">
      {tb.map((t, i) =>
        t !== ta[i] ? (
          <mark key={i} className={cx("rounded px-0.5", tone === "cex" ? "bg-cex/25 text-cex" : "bg-proof/20 text-proof")}>
            {t}
          </mark>
        ) : (
          <span key={i}>{t}</span>
        ),
      )}
    </code>
  );
}

export function CounterexamplePanel({ c, source, gap }: { c: Counterexample; source: "proptest" | "kani"; gap?: string }) {
  return (
    <div className="overflow-hidden rounded-xl border border-cex/30 bg-cex-bg/40">
      <div className="flex items-center gap-2 border-b border-cex/20 px-4 py-2.5">
        <ShieldAlert size={15} className="text-cex" />
        <span className="text-sm font-semibold text-cex">Counterexample</span>
        <span className="text-xs text-ink-3">found by {source === "kani" ? "Kani (exhaustive search)" : "property tests"}</span>
        <span className="ml-auto max-w-[50%] truncate font-mono text-[11px] text-ink-3" title={c.failedProperty}>
          {c.failedProperty}
        </span>
      </div>
      <div className="flex flex-col gap-4 px-4 py-4">
        <InputView input={c.input} />
        <div className="grid grid-cols-1 gap-3 md:grid-cols-2">
          <div className="rounded-lg border border-line bg-bg/70 px-3 py-2.5">
            <div className="mb-1 font-mono text-[10.5px] tracking-widest text-ink-3">EXPECTED · reference</div>
            <DiffText a={c.got} b={c.expected} tone="proof" />
          </div>
          <div className="rounded-lg border border-cex/30 bg-bg/70 px-3 py-2.5">
            <div className="mb-1 font-mono text-[10.5px] tracking-widest text-cex/80">GOT · candidate</div>
            <DiffText a={c.expected} b={c.got} tone="cex" />
          </div>
        </div>
        {gap && (
          <div className="flex items-start gap-2 rounded-lg border border-warn/30 bg-warn-bg px-3 py-2 text-xs text-warn">
            <Sparkles size={14} className="mt-0.5 shrink-0" />
            <span>
              <b>The model did not consider this.</b> {gap.replace(/^The model did not list this input class: /, "Missing from its edge-case list: ")}
            </span>
          </div>
        )}
      </div>
    </div>
  );
}

export function BenchPanel({ rows }: { rows: BenchFn[] }) {
  const max = Math.max(...rows.flatMap((r) => [r.refNs * (1 + (r.refCi ?? 0) / 100), r.bestNs * (1 + (r.bestCi ?? 0) / 100), r.candNs * (1 + (r.candCi ?? 0) / 100)]), 0.0001);
  return (
    <div className="flex flex-col gap-4">
      {rows.map((r) => {
        const bars: { label: string; ns: number; ci?: number; cls: string }[] = [
          { label: "reference", ns: r.refNs, ci: r.refCi, cls: "bg-ink-3/70" },
          { label: "best", ns: r.bestNs, ci: r.bestCi, cls: "bg-info/80" },
          { label: "candidate", ns: r.candNs, ci: r.candCi, cls: r.changed === false ? "bg-ink-3/40" : (r.gainPct ?? 0) >= 0 ? "bg-proof" : "bg-cex" },
        ];
        return (
          <div key={r.fn}>
            <div className="mb-1.5 flex items-center gap-2 text-xs">
              <span className="font-mono text-ink">{r.fn}</span>
              {r.changed === false ? (
                <Badge tone="muted">unchanged · ignored</Badge>
              ) : (
                <Badge tone={(r.gainPct ?? 0) >= 5 ? "proof" : (r.gainPct ?? 0) < -2 ? "cex" : "muted"}>
                  {(r.gainPct ?? 0) > 0 ? "+" : ""}
                  {r.gainPct}% vs best
                </Badge>
              )}
              <span className="ml-auto text-ink-3">ns per call · 95% CI</span>
            </div>
            <div className="flex flex-col gap-1">
              {bars.map((b) => {
                const w = (b.ns / max) * 100;
                const e = ((b.ns * (b.ci ?? 0)) / 100 / max) * 100;
                return (
                  <div key={b.label} className="flex items-center gap-2">
                    <span className="w-[72px] shrink-0 text-right text-[11px] text-ink-3">{b.label}</span>
                    <div className="relative h-4 flex-1 rounded-sm bg-bg">
                      <div className={cx("absolute inset-y-0 left-0 rounded-sm transition-[width] duration-700", b.cls)} style={{ width: `${w}%` }} />
                      {e > 0.2 && <div className="absolute top-1/2 h-2.5 -translate-y-1/2 border-x border-ink/70" style={{ left: `${Math.max(0, w - e)}%`, width: `${2 * e}%` }}>
                        <div className="absolute top-1/2 h-px w-full bg-ink/70" />
                      </div>}
                    </div>
                    <span className="tabular w-[70px] shrink-0 font-mono text-[11px] text-ink-2">{fmtNs(b.ns)}</span>
                  </div>
                );
              })}
            </div>
          </div>
        );
      })}
    </div>
  );
}
