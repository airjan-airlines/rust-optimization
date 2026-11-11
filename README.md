# Verified LLM Optimizer (Rust + Kani)

See `SPEC.md`. Status: phases 0–1 done (Kani spike, `vlab` CLI + generator, 2-case seed corpus).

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
