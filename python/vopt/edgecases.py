"""When a counterexample's input class is missing from the model's `edge_cases_considered`,
point out the gap. A heuristic: describe the failing input with a few coarse features and look
for any of them in the model's list."""
from __future__ import annotations

import re
from typing import Optional


def input_features(c: dict) -> list[tuple[str, re.Pattern]]:
    f: list[tuple[str, re.Pattern]] = []
    inp = c.get("input", "")
    for name, body in re.findall(r"(\w+) = \[([^\]]*)\]", inp):
        items = [] if body.strip() == "" else [x.strip() for x in body.split(",")]
        n = len(items)
        if n == 0:
            f.append((f"empty `{name}`", re.compile(r"empty|len(gth)?\s*(==|=|is)?\s*0|zero[- ]length|no bytes", re.I)))
        else:
            f.append((f"`{name}` of length {n}", re.compile(rf"len(gth)?\D{{0,12}}{n}\b|\b{n}[- ]byte|\b{n}(th|st|nd|rd)\b|{n} (bytes|elements|values)", re.I)))
        try:
            nums = [float(x) for x in items]
        except ValueError:
            nums = []
        if n > 1 and nums and all(x == nums[0] for x in nums):
            f.append(("all elements equal", re.compile(r"equal|duplicate|same value|all .*same", re.I)))
        if n > 1 and nums and all(i == 0 or nums[i - 1] <= x for i, x in enumerate(nums[:-1])):
            f.append(("mostly sorted input", re.compile(r"sorted|ascending|already", re.I)))
        if any(0x80 <= x <= 0xFF for x in nums):
            f.append(("continuation bytes (>= 0x80)", re.compile(r"continu|high bit|0x80|msb", re.I)))
    for name, v in re.findall(r"(\w+) = (-?\d+)(?=,|$)", inp):
        x = int(v)
        if x == 0:
            f.append((f"`{name}` = 0", re.compile(r"\bzero\b|\b0\b|== ?0", re.I)))
        elif x < 0:
            f.append((f"negative `{name}`", re.compile(r"negative|signed|min", re.I)))
        elif x >= 1 << 63 or x == (1 << 32) - 1 or x == (1 << 64) - 1:
            f.append((f"`{name}` near the type maximum", re.compile(r"max|overflow|large|2\^|top bit|high bit", re.I)))
    if re.search(r"panic", c.get("got", ""), re.I):
        f.append(("a panic in the candidate", re.compile(r"panic|overflow|out of bounds|index", re.I)))
    if re.search(r"overflow", c.get("failedProperty", ""), re.I):
        f.append(("arithmetic overflow", re.compile(r"overflow|wrap", re.I)))
    if re.search(r"unwind", c.get("failedProperty", ""), re.I):
        f.append(("a loop running past its bound", re.compile(r"loop|iteration|bound|terminat", re.I)))
    return f


def edge_case_gap(c: dict, considered: list[str]) -> Optional[str]:
    feats = input_features(c)
    if not feats:
        return None
    text = " | ".join(considered)
    missing = [label for label, rx in feats if not rx.search(text)]
    if len(missing) < len(feats):
        return None
    return f"The model did not list this input class: {', '.join(missing)}."
