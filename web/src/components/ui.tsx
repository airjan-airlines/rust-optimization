import { Check, Circle, LoaderCircle, Minus, X } from "lucide-react";
import type { ReactNode } from "react";
import type { StepStatus } from "../state/reducer";

export const cx = (...c: (string | false | null | undefined)[]) => c.filter(Boolean).join(" ");

export function fmtMs(ms?: number | null): string {
  if (ms === undefined || ms === null) return "";
  if (ms < 1000) return `${Math.round(ms)} ms`;
  if (ms < 60_000) return `${(ms / 1000).toFixed(ms < 10_000 ? 1 : 0)} s`;
  const m = Math.floor(ms / 60_000);
  return `${m}m ${Math.round((ms % 60_000) / 1000)}s`;
}

export function fmtNs(ns?: number | null): string {
  if (ns === undefined || ns === null || !isFinite(ns)) return "–";
  return ns < 10 ? `${ns.toFixed(2)} ns` : ns < 100 ? `${ns.toFixed(1)} ns` : `${Math.round(ns)} ns`;
}

export function StatusIcon({ s, size = 15 }: { s: StepStatus; size?: number }) {
  switch (s) {
    case "running":
      return <LoaderCircle size={size} className="animate-spin text-info" />;
    case "ok":
      return <Check size={size} strokeWidth={2.75} className="text-proof" />;
    case "fail":
      return <X size={size} strokeWidth={2.75} className="text-cex" />;
    case "skipped":
      return <Minus size={size} className="text-ink-3" />;
    default:
      return <Circle size={size - 3} className="text-line-2" />;
  }
}

type Tone = "proof" | "cex" | "warn" | "model" | "info" | "muted";
const tones: Record<Tone, string> = {
  proof: "bg-proof-bg text-proof border-proof/30",
  cex: "bg-cex-bg text-cex border-cex/30",
  warn: "bg-warn-bg text-warn border-warn/30",
  model: "bg-model-bg text-model border-line-2",
  info: "bg-info/10 text-info border-info/30",
  muted: "bg-panel-2 text-ink-2 border-line",
};

export function Badge({ tone, children, className }: { tone: Tone; children: ReactNode; className?: string }) {
  return <span className={cx("chip border font-medium", tones[tone], className)}>{children}</span>;
}

/** A labelled section with the speaker's voice: the model (neutral) or the verifier (accent). */
export function Voice({ who, title, right, children, className }: { who: "model" | "verifier" | "system"; title: ReactNode; right?: ReactNode; children: ReactNode; className?: string }) {
  const label = who === "model" ? "MODEL" : who === "verifier" ? "VERIFIER" : "SYSTEM";
  const dot = who === "model" ? "bg-model" : who === "verifier" ? "bg-proof" : "bg-info";
  return (
    <section className={cx("px-5 py-4", className)}>
      <header className="mb-3 flex items-center gap-2">
        <span className={cx("h-1.5 w-1.5 rounded-full", dot)} />
        <span className="font-mono text-[10.5px] tracking-[0.14em] text-ink-3">{label}</span>
        <span className="text-[13px] font-semibold text-ink">{title}</span>
        <div className="ml-auto">{right}</div>
      </header>
      {children}
    </section>
  );
}

export function Segmented<T extends string>({ value, options, onChange }: { value: T; options: { value: T; label: string }[]; onChange: (v: T) => void }) {
  return (
    <div className="inline-flex rounded-lg border border-line bg-bg p-0.5">
      {options.map((o) => (
        <button
          key={o.value}
          onClick={() => onChange(o.value)}
          className={cx("rounded-md px-2.5 py-1 text-xs font-medium transition-colors", value === o.value ? "bg-panel-2 text-ink shadow-sm" : "text-ink-3 hover:text-ink-2")}
        >
          {o.label}
        </button>
      ))}
    </div>
  );
}
