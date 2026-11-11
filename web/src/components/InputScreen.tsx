import Editor, { type OnMount } from "@monaco-editor/react";
import { AlertTriangle, ChevronDown, FileCode2, Play, ShieldCheck } from "lucide-react";
import { useEffect, useRef, useState } from "react";
import type { EntrySpec, RunOptions } from "../../../shared/events.ts";
import { api, type CheckResult, type Config, type CorpusCase } from "../api";
import { monaco } from "../monaco";
import { Badge, cx } from "./ui";

type Props = {
  config: Config | null;
  corpus: CorpusCase[];
  onRun: (source: string, corpusId: string | undefined, options: Partial<RunOptions>) => void;
  starting: boolean;
};

export function InputScreen({ config, corpus, onRun, starting }: Props) {
  const [source, setSource] = useState("");
  const [corpusId, setCorpusId] = useState<string | undefined>();
  const [check, setCheck] = useState<CheckResult | null>(null);
  const [checking, setChecking] = useState(false);
  const [opts, setOpts] = useState<Partial<RunOptions>>({});
  const editorRef = useRef<Parameters<OnMount>[0] | null>(null);

  // Preload the default example (varint) once the corpus arrives.
  useEffect(() => {
    if (!source && corpus.length) {
      const c = corpus.find((x) => x.id === "varint") ?? corpus[0];
      setSource(c.reference);
      setCorpusId(c.id);
    }
  }, [corpus]); // eslint-disable-line react-hooks/exhaustive-deps

  useEffect(() => {
    if (config) setOpts(config.defaults);
  }, [config]);

  // Live contract check, debounced.
  useEffect(() => {
    if (!source.trim()) return setCheck(null);
    setChecking(true);
    const t = setTimeout(() => {
      api
        .check(source)
        .then(setCheck)
        .catch(() => setCheck(null))
        .finally(() => setChecking(false));
    }, 350);
    return () => clearTimeout(t);
  }, [source]);

  // Violations as editor squiggles, labelled with the rule name.
  useEffect(() => {
    const model = editorRef.current?.getModel();
    if (!model) return;
    monaco.editor.setModelMarkers(
      model,
      "contract",
      (check?.violations ?? []).map((v) => ({
        severity: monaco.MarkerSeverity.Error,
        message: `[${v.rule}] ${v.msg}`,
        startLineNumber: Math.max(1, Math.min(v.line, model.getLineCount())),
        endLineNumber: Math.max(1, Math.min(v.line, model.getLineCount())),
        startColumn: 1,
        endColumn: model.getLineMaxColumn(Math.max(1, Math.min(v.line, model.getLineCount()))),
      })),
    );
  }, [check]);

  const valid = !!check?.ok && !checking;
  const lines = source.split("\n").length;
  const set = <K extends keyof RunOptions>(k: K, v: RunOptions[K]) => setOpts((o) => ({ ...o, [k]: v }));

  return (
    <div className="mx-auto grid max-w-[1500px] grid-cols-1 gap-5 px-6 py-6 lg:grid-cols-[minmax(0,1fr)_400px]">
      <div className="panel flex min-h-[640px] flex-col overflow-hidden">
        <div className="flex items-center gap-3 border-b border-line px-4 py-2.5">
          <FileCode2 size={16} className="text-ink-3" />
          <span className="text-sm font-medium">Paste a Rust module</span>
          <span className="tabular text-xs text-ink-3">{lines} / 300 lines</span>
          <div className="relative ml-auto">
            <select
              className="appearance-none rounded-lg border border-line bg-panel-2 py-1.5 pl-3 pr-8 text-xs font-medium text-ink-2 outline-none hover:border-line-2"
              value={corpusId ?? ""}
              onChange={(e) => {
                const c = corpus.find((x) => x.id === e.target.value);
                if (c) {
                  setSource(c.reference);
                  setCorpusId(c.id);
                }
              }}
            >
              <option value="" disabled>
                Load example…
              </option>
              {corpus.map((c) => (
                <option key={c.id} value={c.id}>
                  {c.id} — {c.meta.category ?? "example"}
                </option>
              ))}
            </select>
            <ChevronDown size={14} className="pointer-events-none absolute right-2.5 top-2 text-ink-3" />
          </div>
        </div>
        <div className="min-h-0 flex-1">
          <Editor
            language="rust"
            theme="vlab"
            value={source}
            onMount={(ed) => (editorRef.current = ed)}
            onChange={(v) => {
              setSource(v ?? "");
              const c = corpus.find((x) => x.id === corpusId);
              if (c && v !== c.reference) setCorpusId(undefined);
            }}
            options={{
              fontFamily: "JetBrains Mono Variable",
              fontSize: 13,
              lineHeight: 20,
              minimap: { enabled: false },
              scrollBeyondLastLine: false,
              padding: { top: 14 },
              renderLineHighlight: "line",
              tabSize: 4,
            }}
          />
        </div>
      </div>

      <aside className="flex flex-col gap-4">
        <ContractPanel check={check} checking={checking} />
        <OptionsPanel opts={opts} set={set} />
        <button
          disabled={!valid || starting}
          onClick={() => onRun(source, corpusId, opts)}
          className={cx(
            "group flex h-12 items-center justify-center gap-2 rounded-xl text-sm font-semibold transition-all",
            valid && !starting ? "bg-proof text-[#03231a] shadow-[0_0_0_1px_#10b98166,0_8px_30px_-8px_#10b98188] hover:brightness-110 active:scale-[0.99]" : "cursor-not-allowed bg-panel-2 text-ink-3",
          )}
        >
          <Play size={16} className={valid ? "fill-current" : ""} />
          {starting ? "Starting…" : valid ? "Run" : "Fix the contract violations to run"}
        </button>
      </aside>
    </div>
  );
}

function ContractPanel({ check, checking }: { check: CheckResult | null; checking: boolean }) {
  return (
    <div className="panel">
      <div className="flex items-center gap-2 border-b border-line px-4 py-3">
        <ShieldCheck size={16} className={check?.ok ? "text-proof" : "text-ink-3"} />
        <span className="text-sm font-semibold">Input contract</span>
        <div className="ml-auto">
          {checking ? (
            <Badge tone="muted">checking…</Badge>
          ) : check?.ok ? (
            <Badge tone="proof">valid · {check.entries.length} pub fn</Badge>
          ) : check ? (
            <Badge tone="cex">{check.violations.length} violation{check.violations.length === 1 ? "" : "s"}</Badge>
          ) : null}
        </div>
      </div>
      <div className="flex max-h-[380px] flex-col gap-2 overflow-y-auto p-3">
        {check?.violations.map((v, i) => (
          <div key={i} className="flex gap-2.5 rounded-lg border border-cex/25 bg-cex-bg/60 px-3 py-2 text-xs">
            <AlertTriangle size={14} className="mt-0.5 shrink-0 text-cex" />
            <div>
              <div className="font-mono text-[11px] text-cex">
                {v.rule} · line {v.line}
              </div>
              <div className="mt-0.5 text-ink-2">{v.msg}</div>
            </div>
          </div>
        ))}
        {check?.ok && check.entries.map((e) => <EntryCard key={e.name} e={e} />)}
        {!check && !checking && <div className="px-1 py-2 text-xs text-ink-3">Paste a module with one or more `pub fn`s.</div>}
      </div>
    </div>
  );
}

export function EntryCard({ e }: { e: EntrySpec }) {
  return (
    <div className="rounded-lg border border-line bg-panel-2 px-3 py-2.5">
      <div className="break-words font-mono text-[11.5px] leading-5 text-ink">{e.signature.replace(/^pub fn /, "")}</div>
      <div className="mt-2 flex flex-wrap gap-1.5">
        {Object.entries(e.bounds).map(([k, v]) => (
          <Badge key={k} tone="info">
            {k}.len() ≤ {v}
          </Badge>
        ))}
        {e.requires.map((r) => (
          <Badge key={r} tone="warn">
            requires {r}
          </Badge>
        ))}
        <Badge tone="muted">unwind {e.unwind}</Badge>
        {e.slowHints?.includes("128-bit integers") && <Badge tone="warn">u128: slow proofs</Badge>}
      </div>
    </div>
  );
}

function OptionsPanel({ opts, set }: { opts: Partial<RunOptions>; set: <K extends keyof RunOptions>(k: K, v: RunOptions[K]) => void }) {
  const num = (k: keyof RunOptions, label: string, min: number, max: number, suffix = "") => (
    <label className="flex items-center justify-between gap-3 text-xs">
      <span className="text-ink-2">{label}</span>
      <span className="flex items-center gap-1">
        <input
          type="number"
          min={min}
          max={max}
          value={(opts[k] as number | undefined) ?? ""}
          onChange={(e) => set(k, Number(e.target.value) as never)}
          className="tabular w-16 rounded-md border border-line bg-bg px-2 py-1 text-right font-mono text-ink outline-none focus:border-line-2"
        />
        <span className="w-4 text-ink-3">{suffix}</span>
      </span>
    </label>
  );
  return (
    <details className="panel group">
      <summary className="flex cursor-pointer list-none items-center gap-2 px-4 py-3 text-sm font-semibold">
        Run settings
        <span className="ml-1 text-xs font-normal text-ink-3">
          {opts.proposer === "scripted" ? "scripted" : opts.model}{opts.proposer !== "scripted" && opts.style === "bold" ? " · bold" : ""} · {opts.maxAttempts} attempts
        </span>
        <ChevronDown size={14} className="ml-auto text-ink-3 transition-transform group-open:rotate-180" />
      </summary>
      <div className="flex flex-col gap-2.5 border-t border-line px-4 py-3">
        <label className="flex items-center justify-between gap-3 text-xs">
          <span className="text-ink-2">Proposer</span>
          <select value={opts.proposer} onChange={(e) => set("proposer", e.target.value)} className="rounded-md border border-line bg-bg px-2 py-1 text-ink outline-none">
            <option value="openai">OpenAI</option>
            <option value="scripted">Scripted (corpus candidates)</option>
          </select>
        </label>
        {opts.proposer !== "scripted" && (
          <>
            <label className="flex items-center justify-between gap-3 text-xs">
              <span className="text-ink-2">Model</span>
              <input value={opts.model ?? ""} onChange={(e) => set("model", e.target.value)} className="w-40 rounded-md border border-line bg-bg px-2 py-1 font-mono text-ink outline-none" />
            </label>
            <label className="flex items-center justify-between gap-3 text-xs">
              <span className="text-ink-2">Prompt style</span>
              <select value={opts.style ?? "default"} onChange={(e) => set("style", e.target.value as RunOptions["style"])} className="rounded-md border border-line bg-bg px-2 py-1 text-ink outline-none">
                <option value="default">Careful (default)</option>
                <option value="bold">Bold: big, risky wins</option>
              </select>
            </label>
            <label className="flex items-center justify-between gap-3 text-xs">
              <span className="text-ink-2">Reasoning effort</span>
              <select value={opts.reasoningEffort} onChange={(e) => set("reasoningEffort", e.target.value)} className="rounded-md border border-line bg-bg px-2 py-1 text-ink outline-none">
                {["low", "medium", "high", "xhigh", "max"].map((x) => (
                  <option key={x}>{x}</option>
                ))}
              </select>
            </label>
          </>
        )}
        {num("maxAttempts", "Max attempts", 1, 50)}
        {num("plateau", "Stop after N attempts without improvement (0 = off)", 0, 50)}
        {num("minGainPct", "Required gain", 0, 100, "%")}
        {num("maxRegressPct", "Allowed regression (changed fns)", 0, 100, "%")}
        {num("kaniTimeoutSec", "Kani timeout per harness", 10, 7200, "s")}
      </div>
    </details>
  );
}
