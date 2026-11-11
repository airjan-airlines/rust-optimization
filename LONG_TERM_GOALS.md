# Long-term goals

Things we chose not to do for the demo, and where we'd like to end up. Each item says what
we do today and what "done" looks like.

## North star: trustworthy speed measurements

**Today.** Each attempt is benchmarked once: reference, best and candidate are interleaved
in one process for 60 rounds, and we report the median with a bootstrap 95% CI. A function
must improve by ≥ 5%, and no *changed* function may regress by more than 5%. Functions whose
reachable code is identical to the current best are ignored (their differences are noise).

**The problem.** The CI only captures noise *within* one binary. Most of the real noise is
*between* compiles: code layout and alignment shift each time, so identical code measured
−2.1% in one build and −0.2% in the next while the CI said ±0.5%.

**Goal.** A verdict of "faster" or "slower" should be one we'd stand behind statistically.
- [ ] **Re-run when close.** If a gain or regression lands within a small band around a
      threshold (e.g. ±2 points of 5%), rebuild and re-run before deciding.
- [ ] **Layout randomization.** Build the bench binary several times with different
      function alignment / link order (e.g. `-C llvm-args=-align-all-functions=…`,
      shuffled codegen units) and pool the samples, so layout luck averages out.
- [ ] **Between-build confidence intervals.** Report a CI over builds, not just over rounds;
      accept only if the whole interval clears the threshold.
- [ ] **Empirical noise floor.** Use reference vs best (identical code before the first
      accept) as a live A/A test; widen thresholds when the machine is noisy.
- [ ] **Pin the environment.** CPU frequency pinning / performance cores where the OS
      allows, plus a "quiet machine" check before benchmarking.
- [ ] **Latency vs throughput.** Today's loop measures throughput over a batch (sub-ns
      numbers for tiny functions). Add a dependent-chain latency mode and show both.

## Verification

- [ ] **Unbounded proofs.** Today proofs hold for inputs within `@bound` / `@unwind`. Look
      at loop contracts / k-induction so some cases are proved for all lengths.
- [ ] **Incremental proofs.** Skip Kani for functions whose fingerprint did not change since
      the last proof (the fingerprint already exists for benchmarking).
- [ ] **Faster hard proofs.** sort8 takes ~8 min. Try solver portfolios in parallel
      (CaDiCaL, Kissat, MiniSat at once), and the bit-width hints in SPEC 5.6.
- [ ] **Machine-code equivalence.** The proof is at source level; the compiler is trusted.
      Explore translation validation (e.g. Alive2-style checks) for the hot path.

## Sandbox

- [ ] **Docker backend** (SPEC section 11): no network, CPU/memory limits, throwaway
      filesystem, behind the same stage interface as the local runner.
- [ ] Until then, consider macOS `sandbox-exec` profiles for the local runner.

## Contract (what you can paste)

- [ ] Floats with bit-exact equality (`to_bits`), bounded `Vec<T>`, `char`.
- [ ] `impl` blocks and methods on pasted types.
- [ ] Multi-file input.

## Corpus

- [ ] Grow from 2 cases to 25–40 across the SPEC section 9 categories, each with a
      known-good and two known-bads (one that only Kani catches).
- [ ] Record Kani times in `meta.toml`; tag > 10 min cases as `stress`.
- [ ] Run `vlab corpus-test` in CI.

## LLM loop

### Getting real counterexamples on camera
In the first unattended runs (gpt-6-astra, high effort; varint and sort8, 10 attempts) every
candidate was correct: zero counterexamples. The demo's best moment is Kani catching a real
model mistake and the model fixing it, so we want runs where that happens naturally. Try all three,
and record per case how often a counterexample shows up:
- [ ] **A. Cheaper / less careful model:** `--effort low`, or a budget model such as `gpt-6-luna`.
- [ ] **B. Harder corpus cases** where mistakes are likely: table-driven CRC-16, parsing up to 10 ASCII
      digits, `u32` to decimal, branchless abs/midpoint/saturating math with overflow edges.
- [ ] **C. Bolder prompt:** ask for 2× speedups and say risky tricks are welcome because the verifier
      catches mistakes (a `--style bold` flag, so the default prompt stays as is).
      Built (`--style bold`). First run (varint, 2026-11-10): 4 real attempts before the API account ran
      out of credits; 2 accepted (encoded_len x5.6, decode x1.07), 2 rejected as not faster (including a
      SWAR 8-bytes-at-once `encode` that was correct), 0 counterexamples. Needs more runs; try sort8 next.
      sort8 bold run (GUI, 8 attempts): #1 accepted (network, +36%), #2 bitonic 4-lane batches 32% slower,
      #3/#4 rewired networks correct but only +2-3%, #5-#8 lost to a network outage. 0 counterexamples.
      The model looks capped on sort8 (19 comparators is optimal for n=8), so it stops taking risks.
      Next: harder cases (B) where the fast path is genuinely tricky.
- Not doing: injecting a known-bad candidate unless it is clearly labelled as injected in the UI.

- [ ] Compare models on the same corpus (same proof gate, different proposers).
- [ ] Better edge-case gap detection (today a regex heuristic over the counterexample).
