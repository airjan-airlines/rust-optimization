# Phase 0 spike (Kani 0.68.0, CBMC 6.11.0, aarch64-apple-darwin)

`cd varint && cargo kani --harness <name>`

| Harness | Result | Time |
|---|---|---|
| sanity_decode (reference alone) | SUCCESSFUL, 0/26 failed, cover 1/1 | 0.22 s |
| equiv_decode_good (fast paths) | SUCCESSFUL, 0/153 failed, cover 1/1 | 0.49 s |
| equiv_decode_bad (no 10th-byte check) | FAILED: equivalence assert | <1 s |

Findings for the VERIFY items in SPEC.md:
- `kani::cover!(cond, "msg")` works. **A vacuous harness (`assume(false)`) still prints
  `VERIFICATION:- SUCCESSFUL`**, only `0 of 1 cover properties satisfied (1 unreachable)`
  reveals it. vlab must treat an unsatisfied cover as a `vacuous` failure.
- `-Z concrete-playback --concrete-playback=print` works; it emits one test per failing
  property (cover included) with `concrete_vals` in `kani::any()` call order, little-endian bytes.
- `--solver kissat` and `--solver minisat` both work (fallback chain available).
- Too-small `#[kani::unwind]` → `unwinding assertion loop N` FAILURE (not a silent pass).
- No JSON output mode; vlab parses the regular text output.
