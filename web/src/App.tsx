import { ChevronDown, History, Plus, ShieldCheck, Square } from "lucide-react";
import { useCallback, useEffect, useReducer, useState } from "react";
import type { RunOptions } from "../../shared/events.ts";
import { api, subscribe, type Config, type CorpusCase, type SavedRun } from "./api";
import { InputScreen } from "./components/InputScreen";
import { RunView } from "./components/RunView";
import { Badge, cx } from "./components/ui";
import { initialRun, isLive, reducer } from "./state/reducer";

const runFromHash = () => /^#\/run\/([\w.-]+)$/.exec(location.hash)?.[1] ?? null;

export function App() {
  const [config, setConfig] = useState<Config | null>(null);
  const [corpus, setCorpus] = useState<CorpusCase[]>([]);
  const [saved, setSaved] = useState<SavedRun[]>([]);
  const [runId, setRunId] = useState<string | null>(runFromHash());
  const [run, dispatch] = useReducer(reducer, undefined, initialRun);
  const [starting, setStarting] = useState(false);
  const [error, setError] = useState<string | null>(null);

  useEffect(() => {
    api.config().then(setConfig).catch((e) => setError(`Orchestrator not reachable: ${e.message}`));
    api.corpus().then(setCorpus).catch(() => {});
  }, []);
  const refreshSaved = useCallback(() => api.runs().then(setSaved).catch(() => {}), []);
  useEffect(() => {
    refreshSaved();
  }, [refreshSaved, runId]);

  useEffect(() => {
    const onHash = () => setRunId(runFromHash());
    window.addEventListener("hashchange", onHash);
    return () => window.removeEventListener("hashchange", onHash);
  }, []);

  // Stream (or replay) the selected run.
  useEffect(() => {
    dispatch({ type: "reset" });
    if (!runId) return;
    return subscribe(runId, (events) => dispatch({ type: "events", events }), refreshSaved);
  }, [runId, refreshSaved]);

  const start = async (source: string, corpusId: string | undefined, options: Partial<RunOptions>) => {
    setStarting(true);
    try {
      const { runId } = await api.start(source, corpusId, options);
      location.hash = `#/run/${runId}`;
    } catch (e) {
      setError((e as Error).message);
    } finally {
      setStarting(false);
    }
  };

  const live = isLive(run);
  return (
    <div className="min-h-full">
      <TopBar
        config={config}
        model={run.versions?.model ?? (config?.defaults.proposer === "scripted" ? "scripted" : config?.defaults.model)}
        saved={saved}
        runId={runId}
        live={live}
        onNew={() => (location.hash = "")}
        onStop={() => runId && api.stop(runId)}
      />
      {error && (
        <div className="mx-auto mt-4 max-w-[1500px] px-6">
          <div className="rounded-lg border border-cex/30 bg-cex-bg px-4 py-2.5 text-sm text-cex">{error}</div>
        </div>
      )}
      {runId ? <RunView run={run} /> : <InputScreen config={config} corpus={corpus} onRun={start} starting={starting} />}
    </div>
  );
}

function TopBar({ config, model, saved, runId, live, onNew, onStop }: { config: Config | null; model?: string; saved: SavedRun[]; runId: string | null; live: boolean; onNew: () => void; onStop: () => void }) {
  return (
    <header className="sticky top-0 z-20 border-b border-line bg-bg/85 backdrop-blur-md">
      <div className="mx-auto flex h-14 max-w-[1500px] items-center gap-4 px-6">
        <a href="#" className="flex items-center gap-2.5">
          <span className="flex h-7 w-7 items-center justify-center rounded-lg bg-proof text-[#03231a]">
            <ShieldCheck size={16} strokeWidth={2.5} />
          </span>
          <span className="text-[15px] font-semibold tracking-tight">Verified Optimizer</span>
          <span className="hidden text-xs text-ink-3 sm:inline">LLM proposes · Kani proves</span>
        </a>
        <div className="ml-auto flex items-center gap-2">
          <div className="relative">
            <History size={14} className="pointer-events-none absolute left-2.5 top-2 text-ink-3" />
            <select
              className="max-w-[260px] appearance-none truncate rounded-lg border border-line bg-panel py-1.5 pl-8 pr-8 text-xs text-ink-2 outline-none hover:border-line-2"
              value={runId ?? ""}
              onChange={(e) => (location.hash = e.target.value ? `#/run/${e.target.value}` : "")}
            >
              <option value="">Replay a saved run…</option>
              {saved.map((r) => (
                <option key={r.id} value={r.id}>
                  {r.id}
                  {r.proposer ? ` (${r.proposer})` : ""}
                  {r.live ? " · live" : ""}
                </option>
              ))}
            </select>
            <ChevronDown size={14} className="pointer-events-none absolute right-2.5 top-2 text-ink-3" />
          </div>
          {runId && (
            <button onClick={onNew} className="flex items-center gap-1.5 rounded-lg border border-line bg-panel px-3 py-1.5 text-xs font-medium text-ink-2 hover:text-ink">
              <Plus size={14} /> New run
            </button>
          )}
          {live && (
            <button onClick={onStop} className="flex items-center gap-1.5 rounded-lg border border-cex/40 bg-cex-bg px-3 py-1.5 text-xs font-medium text-cex hover:brightness-125">
              <Square size={12} className="fill-current" /> Stop
            </button>
          )}
          <div className={cx("ml-2 hidden items-center gap-1.5 md:flex")}>
            {model && <Badge tone="model">{model}</Badge>}
            {config && <Badge tone="muted">Kani {config.versions.kani}</Badge>}
          </div>
        </div>
      </div>
    </header>
  );
}
