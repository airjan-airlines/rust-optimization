#!/bin/sh
# Re-check which Rust constructs this Verus/vstd version supports. One file per construct.
# "NOT SUPPORTED" = Verus rejects the construct; "proof failed" = supported, the proof needs work
# (some tests below are expected to fail: see README.md).
V=${VERUS_DIR:-$HOME/tools/verus/verus-arm64-macos}
cd "$(dirname "$0")"
for f in *.rs; do
  out=$(VERUS_Z3_PATH=$V/./z3 "$V/verus" "$f" 2>&1)
  r=$(echo "$out" | grep -oE "verification results:: [0-9]+ verified, [0-9]+ errors" | tail -1)
  if [ -z "$r" ]; then r="NOT SUPPORTED: $(echo "$out" | grep -m1 '^error' | cut -c1-160)"
  elif ! echo "$r" | grep -q " 0 errors"; then r="proof failed ($r)"; else r="ok ($r)"; fi
  echo "${f%.rs}: $r"
done
