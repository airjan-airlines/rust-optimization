# Verified LLM Optimizer (Rust + Kani)

See `SPEC.md`. Status: phases 0–4 done (Kani spike, `vlab` CLI + generator, 2-case seed corpus, orchestrator, OpenAI loop).

## vlab

```sh
cd rust/vlab && cargo build --release
V=rust/vlab/target/release/vlab
$V check  --paste corpus/varint/reference.rs           # contract check
$V gen    --paste corpus/varint/reference.rs --out work/demo
$V verify --ws work/demo --fn decode --sanity           # reference is panic-free
$V guard  --ws work/demo --candidate corpus/varint/known_good/fast.rs
$V build  --ws work/demo
$V test   --ws work/demo                                # proptest, ref vs candidate
$V bench  --ws work/demo                                # ref / best / candidate
$V verify --ws work/demo --fn decode                    # Kani equivalence proof
$V corpus-test                                          # whole corpus (run from repo root)
```

Every subcommand prints one JSON object on stdout; tool output streams to stderr.
Generated workspaces share a build cache in `<parent>/.vlab-target`.

## Orchestrator

```sh
cd orchestrator && pnpm install
pnpm start -- --max-attempts 6 --plateau 3        # API + SSE server on :8787
pnpm run-case varint                              # headless LLM run (needs OPENAI_API_KEY in .env)
pnpm run-case varint --proposer scripted          # no API key: replays corpus candidates
npx tsx src/cli.ts --help                         # all flags (stop rule, gates, model)
```

Every run writes `runs/<runId>.jsonl` (replayable through `GET /api/runs/<id>/events`).
API: `GET /api/config`, `GET /api/corpus`, `POST /api/check`, `POST /api/runs`,
`GET /api/runs/<id>/events` (SSE), `POST /api/runs/<id>/stop`, `GET /api/runs/<id>.jsonl`.

## LLM

`.env` in the repo root: `OPENAI_API_KEY=...` (optional `OPENAI_MODEL`, `OPENAI_EFFORT`).
Default model `gpt-6-astra` with reasoning effort `high` (`--model`, `--effort` to change).
Responses API, streamed reasoning summaries, strict JSON-schema output (SPEC 6.1).
Reasoning models reject `temperature`, so it is only sent with `--effort none`.
