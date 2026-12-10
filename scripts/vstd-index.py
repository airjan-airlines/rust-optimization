#!/usr/bin/env python3
"""Build a compact index of vstd lemma/spec signatures for the Verus system prompt.
Usage: vstd-index.py <vstd source dir> > orchestrator/prompts/vstd_index.md"""
import re, sys, os
root = sys.argv[1]
FILES = ["arithmetic/div_mod.rs", "arithmetic/mul.rs", "arithmetic/power.rs", "arithmetic/power2.rs",
         "arithmetic/logarithm.rs", "bits.rs", "std_specs/bits.rs", "std_specs/num.rs", "seq.rs", "seq_lib.rs",
         "array.rs", "slice.rs", "bytes.rs", "endian.rs", "std_specs/vec.rs", "std_specs/slice.rs",
         "std_specs/core.rs", "std_specs/option.rs", "std_specs/result.rs", "string.rs", "raw_ptr.rs", "atomic.rs",
         "simple_pptr.rs", "layout.rs", "set.rs", "set_lib.rs", "multiset.rs", "map.rs"]
SIG = re.compile(r"^\s*pub (?:broadcast |open |closed |uninterp |axiom )*(?:proof|spec) fn |^\s*pub broadcast group |^\s*pub assume_specification")
out = ["# vstd index (version 0.0.0-2026-12-06): public lemmas and spec functions\n",
       "Signatures only (bodies omitted). Module path = file path, e.g. `vstd::arithmetic::div_mod::lemma_fundamental_div_mod`.\n"]
for rel in FILES:
    p = os.path.join(root, rel)
    if not os.path.exists(p):
        continue
    lines = open(p).read().split("\n")
    mod = "vstd::" + rel[:-3].replace("/", "::")
    items = []
    i = 0
    while i < len(lines):
        if SIG.match(lines[i]) and "lemma_" in lines[i] or SIG.match(lines[i]) and ("group" in lines[i] or "spec fn" in lines[i] or "assume_specification" in lines[i]):
            buf = []
            j = i
            while j < len(lines) and j < i + 14:
                l = lines[j].rstrip()
                if l.strip().startswith("//"):
                    j += 1; continue
                buf.append(l.strip())
                if l.endswith("{") or l.endswith(";") or l.strip() == "{":
                    break
                j += 1
            s = " ".join(buf).rstrip("{").strip()
            s = re.sub(r"\s+", " ", s)
            if len(s) > 420:
                s = s[:420] + " …"
            items.append(s)
            i = j + 1
        else:
            i += 1
    if items:
        out.append(f"\n## {mod}\n")
        out.extend(f"- `{s}`" for s in items)
print("\n".join(out))
