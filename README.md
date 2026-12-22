# Verified LLM Optimizer for Rust

An LLM agent makes Rust code faster, and a proof checker proves the new code behaves like the
old code. Nothing the agent says is trusted: every check is re-run by the orchestrator before a
change is accepted, and the final patch is plain Rust.

It started as a demo with Kani (single pasted functions, bounded proofs). It now uses **Verus**
on real crates. Status as of 2026-12-22:

| What | Status | Where |
|---|---|---|
| Pasted functions, Kani or Verus, web UI with replay | built (the original demo) | `SPEC.md`, `orchestrator/`, `web/` |
| One function inside a real crate, proved with Verus | built; two small real wins (`step_wave` ×1.14, `region_offset` ×1.31) | `vopt crate`, `verus-codebase-decisions.md` |
| **Region mode**: the agent changes any number of functions and private types; proofs only at the boundary callers can see | built, fixture-tested | `vopt region`, `verus-expansion-decisions.md` |
| **Atomics**: the "same atomic trace" model, plus stress runs of the crate's tests | built, fixture-tested | `future-directions.md` §1–2 |
| **Floats**: an IEEE 754 model (f64, f32) for Verus; bit-exact contracts, or error bounds | built, validated against the hardware | `spike/float_model/README.md` |
| **Independent bounds**: a separate agent fixes the error bound from the original code only, after optimizing; it cannot be changed | built; bound agent tested live, the full run not yet | `spike/float_model/README.md` |
| A real-crate run of region mode | **not yet** | `future-directions.md` §11 |

What is still missing (SIMD, `unsafe` tricks, parallelism, locks, a few Rust features) and the
candidate target crates are in `future-directions.md`.

## How a region-mode run works

1. **Survey** picks a hot function (or pass `--target FILE:FN`).
2. **Lift**: in a copy of the crate (the ORIGINAL), the agent wraps the code it will touch in
   `verus! {}` and writes contracts. Verus proves them on the unchanged code; an erasure check
   confirms the executable code is byte-for-byte the user's.
3. **Optimize**: in a second copy (the CANDIDATE), the agent changes whatever it likes. The tool
   finds which changed functions unchanged code can observe; those must keep the original's
   contracts, and Verus must prove them on the new code.
4. **Check**: outputs are compared on generated inputs, and the speedup is measured (the crate's
   own benches when it has them).
5. **Finalize**: proof code is erased, the plain-Rust patch is applied, and the crate's tests run
   (many times when atomics are involved).

Every result states its proof scope: preconditions assumed, reviewed std specs and black boxes
trusted, the float model trusted, any error bounds and who chose them.

## Setup

Needs Rust, Python ≥ 3.10, and Verus 0.2026.12.06 in `~/tools/verus/verus-arm64-macos/`.

```sh
cargo build --release --manifest-path rust/vlab/Cargo.toml   # vlab: the checker (Rust, syn + rustc)
cd python && python3 -m venv .venv && .venv/bin/pip install -e '.[agent,dev]'
echo 'OPENAI_API_KEY=...' >> ../.env                         # or GROQ_API_KEY for groq/<model>
```

## Use

```sh
V=python/.venv/bin/vopt
$V region path/to/crate --pkg NAME                        # survey, then optimize the top target
$V region path/to/crate --pkg NAME --target src/x.rs:hot  # a chosen starting point
$V region ... --float-tolerance                           # allow float error-bound contracts
$V region ... --bound-agent                               # an independent agent fixes those bounds
$V region ... --float-bound-file spec.json                # a human fixes them in advance
$V region ... --allow-requires                            # allow preconditions (reported as conditional)
$V crate path/to/crate --pkg NAME                         # older single-function mode
$V run varint                                             # the original pasted-function demo
```

Runs are logged to `runs/` as JSONL. The agent itself calls `vopt region-check RUN --phase
draft|lift|opt` and `vopt region-bound RUN`; the orchestrator re-runs them.

Tests: `cd python && .venv/bin/python -m pytest -q`, `cd rust/vlab && cargo test --release`,
`spike/float_model/run.sh` (float model benchmarks), `spike/float_model/validate/` (hardware
validation of the float model).

## The original demo (Kani, pasted functions, web UI)

```sh
pnpm setup                                   # install deps, build vlab
pnpm start                                   # build the UI, serve everything on http://localhost:8787
pnpm start --proposer scripted               # no API key needed: replays the corpus candidates
```

Replay any saved run from the top-bar dropdown, or open `http://localhost:8787/#/run/<runId>`.
`vlab` subcommands for this mode (`check`, `gen`, `verify`, `guard`, `build`, `test`, `bench`,
`corpus-test`) each print one JSON object; see `SPEC.md`.

## Docs

| File | What |
|---|---|
| `SPEC.md`, `LONG_TERM_GOALS.md`, `REAL_CODE.md` | the original demo's spec, goals, and the move to real code |
| `verus-codebase-decisions.md` | Verus inside real crates: decisions and status |
| `verus-expansion-decisions.md` | region mode: decisions and status |
| `future-directions.md` | what is built, what is not, candidate targets, suggested order |
| `spike/float_model/README.md` | the IEEE float model, contracts, bounds, validation |
| `spike/verus_support/README.md` | which Rust constructs this Verus version supports |
| `docs/upstream/` | drafted upstream vstd fixes |
