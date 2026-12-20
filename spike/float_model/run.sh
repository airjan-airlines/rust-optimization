#!/bin/bash
# Verify each benchmark; print name, verdict, verified/errors, seconds. Usage: ./run.sh [files...]
cd "$(dirname "$0")"
V=$HOME/tools/verus/verus-arm64-macos
for f in ${@:-b*.rs}; do
  t0=$(date +%s.%N 2>/dev/null || date +%s)
  out=$(VERUS_Z3_PATH=$V/./z3 $V/verus --crate-type=lib "$f" 2>&1)
  t1=$(date +%s.%N 2>/dev/null || date +%s)
  res=$(echo "$out" | grep -o "verification results:: [0-9]* verified, [0-9]* errors" | sed 's/verification results:: //')
  adm=$(grep -c "admit()\|assume(" "$f")
  [ -z "$res" ] && res="did not compile: $(echo "$out" | grep -m1 '^error' )"
  printf "%-16s %-40s admits=%s %5.1fs\n" "$f" "$res" "$adm" "$(echo "$t1 - $t0" | bc)"
done
