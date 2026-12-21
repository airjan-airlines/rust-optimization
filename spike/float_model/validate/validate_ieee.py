"""Check every trusted item of ieee64.rs (default) or ieee32.rs (--f32) against this machine.

Part A (section 4a): `gen` / `gen32` (Rust, -O) runs each operation on random + edge inputs. For each
case we compute what section 3 says the result must be, using a transcription of its definitions
(exact Fraction arithmetic; rounding is OUR nearest-even search, not the hardware's), and compare
bits (NaN: only "is NaN" is required). For f32 this includes the f32 <-> f64 casts.
Part B (section 4b): the facts about the format's numbers, on random and edge values.
Part C: negative controls - deliberately wrong rules must be caught.

Usage: python3 validate_ieee.py [--f32] [N]   (needs ./gen or ./gen32, built from gen.rs / gen32.rs)
"""
import math, random, struct, subprocess, sys, os
from fractions import Fraction as Fr
import numpy as np

F32 = "--f32" in sys.argv
# format: total bits W, mantissa bits MB, exponent bits EB
W, MB, EB = (32, 23, 8) if F32 else (64, 52, 11)
BIAS = (1 << (EB - 1)) - 1
NAME = "f32" if F32 else "f64"
HW = np.float32 if F32 else np.float64  # hardware arithmetic in this format
PK = ("<f", "<I") if F32 else ("<d", "<Q")

def f_of(b): return struct.unpack(PK[0], struct.pack(PK[1], b))[0]  # exact value as a Python float
def b_of(x): return struct.unpack(PK[1], struct.pack(PK[0], x))[0]  # x must be representable (or is rounded by struct)
def hw(b): return HW(f_of(b))
def bits_hw(x): return b_of(float(x))  # bits of a hardware result (exact: x is in the format)

# ---------------------------------------------------------------- section 1 (transcribed)
SIGN = 1 << (W - 1)
EMASK = (1 << EB) - 1
INF_BITS = EMASK << MB
def fexp(b): return (b >> MB) & EMASK
def fman(b): return b & ((1 << MB) - 1)
def neg(b): return b >= SIGN
def isnan(b): return (b & ~SIGN) > INF_BITS
def isinf(b): return (b & ~SIGN) == INF_BITS
def fin(b): return (b & ~SIGN) < INF_BITS
def even(b): return fman(b) % 2 == 0
def p2(e): return Fr(2) ** e
MINSUB = 1 - BIAS - MB  # exponent of the smallest subnormal (-1074 / -149)
def fval(b):
    e, m = fexp(b), fman(b)
    mag = Fr(m) * p2(MINSUB) if e == 0 else Fr(m + 2**MB) * p2(e - BIAS - MB)
    return -mag if neg(b) else mag
U = Fr(1, 2**(MB + 1)); UT = U / (1 + U); ETA = p2(MINSUB - 1); TINY = p2(1 - BIAS)
MAXF = (2**(MB + 1) - 1) * p2(BIAS - MB); OVF = p2(BIAS + 1) - p2(BIAS - MB - 1)
def is_zero(b): return fin(b) and fval(b) == 0

# f64 decoding (for the f32 <-> f64 casts)
def fval64(b):
    e, m = (b >> 52) & 0x7ff, b & ((1 << 52) - 1)
    mag = Fr(m) * p2(-1074) if e == 0 else Fr(m + 2**52) * p2(e - 1075)
    return -mag if b >> 63 else mag
def isnan64(b): return (b & ~(1 << 63)) > 0x7ff0000000000000
def isinf64(b): return (b & ~(1 << 63)) == 0x7ff0000000000000
def neg64(b): return bool(b >> 63)

# ---------------------------------------------------------------- section 2 (transcribed)
def up(b):   # next float toward +inf (finite domain), by bits
    if b == SIGN: return 1
    return b - 1 if neg(b) else b + 1
def down(b):
    if b == 0: return SIGN | 1
    return b + 1 if neg(b) else b - 1
def candidates(guess_b):
    c = {guess_b}
    for _ in range(2):
        c |= {up(x) for x in c if fin(x)} | {down(x) for x in c if fin(x)}
    return [x for x in c if fin(x)]
def guess(r):
    """some float near r (double rounding is fine: we search its neighbours)"""
    if abs(r) > MAXF: return b_of(math.copysign(float(MAXF), r))
    return b_of(float(HW(float(r))))
def rne_set(r):
    """all floats f with rne(r, f), searched among neighbours of a guess (they are adjacent)."""
    cs = candidates(guess(r))
    d = min(abs(fval(f) - r) for f in cs)
    near = [f for f in cs if abs(fval(f) - r) == d]
    vals = {fval(f) for f in near}
    return [f for f in near if len(vals) == 1 or even(f)]
def rnd(r):
    s = rne_set(r)
    vals = {fval(f) for f in s}
    assert len(vals) == 1, ("rne not unique", r, vals)
    return vals.pop()
def rnd_sqrt(v):
    g = math.sqrt(float(v)) if v > 0 else 0.0
    cs = [f for f in candidates(guess(Fr(g))) if fval(f) >= 0]
    def nearer_eq(f, g):  # f at least as near to sqrt(v) as g (midpoint-squares form)
        m = (fval(f) + fval(g)) / 2
        return (not (fval(g) < fval(f)) or m * m <= v) and (not (fval(g) > fval(f)) or v <= m * m)
    near = [f for f in cs if all(nearer_eq(f, g) for g in cs)]
    vals = {fval(f) for f in near}
    sel = {fval(f) for f in near if len(vals) == 1 or even(f)}
    assert len(sel) == 1, ("sqrt rne not unique", v)
    return sel.pop()

# ---------------------------------------------------------------- section 3 (transcribed)
def rounded(r, zneg, o):
    if abs(r) >= OVF: return isinf(o) and neg(o) == (r < 0)
    return fin(o) and fval(o) == rnd(r) and (fval(o) != 0 or neg(o) == zneg)
def inf_res(o, s): return isinf(o) and neg(o) == s
def res_add(x, y, o):
    if isnan(x) or isnan(y): return isnan(o)
    if isinf(x) and isinf(y): return isnan(o) if neg(x) != neg(y) else inf_res(o, neg(x))
    if isinf(x): return inf_res(o, neg(x))
    if isinf(y): return inf_res(o, neg(y))
    r = fval(x) + fval(y); return rounded(r, (neg(x) and neg(y)) if r == 0 else r < 0, o)
def res_sub(x, y, o):
    if isnan(x) or isnan(y): return isnan(o)
    if isinf(x) and isinf(y): return isnan(o) if neg(x) == neg(y) else inf_res(o, neg(x))
    if isinf(x): return inf_res(o, neg(x))
    if isinf(y): return inf_res(o, not neg(y))
    r = fval(x) - fval(y); return rounded(r, (neg(x) and not neg(y)) if r == 0 else r < 0, o)
def res_mul(x, y, o):
    s = neg(x) != neg(y)
    if isnan(x) or isnan(y): return isnan(o)
    if (isinf(x) and is_zero(y)) or (isinf(y) and is_zero(x)): return isnan(o)
    if isinf(x) or isinf(y): return inf_res(o, s)
    return rounded(fval(x) * fval(y), s, o)
def res_div(x, y, o):
    s = neg(x) != neg(y)
    if isnan(x) or isnan(y): return isnan(o)
    if (isinf(x) and isinf(y)) or (is_zero(x) and is_zero(y)): return isnan(o)
    if isinf(x): return inf_res(o, s)
    if isinf(y): return is_zero(o) and neg(o) == s
    if is_zero(y): return inf_res(o, s)
    return rounded(fval(x) / fval(y), s, o)
def res_neg(x, o): return o == x ^ SIGN
def res_abs(x, o): return o == x & ~SIGN & (2**W - 1)
def res_sqrt(x, o):
    if isnan(x): return isnan(o)
    if is_zero(x): return o == x
    if neg(x): return isnan(o)
    if isinf(x): return o == x
    return fin(o) and not neg(o) and fval(o) == rnd_sqrt(fval(x))
def res_fma(a, b, c, o):
    s = neg(a) != neg(b)
    if isnan(a) or isnan(b) or isnan(c): return isnan(o)
    if (isinf(a) and is_zero(b)) or (isinf(b) and is_zero(a)): return isnan(o)
    if isinf(a) or isinf(b): return isnan(o) if (isinf(c) and neg(c) != s) else inf_res(o, s)
    if isinf(c): return inf_res(o, neg(c))
    p = fval(a) * fval(b); r = p + fval(c)
    return rounded(r, (p == 0 and fval(c) == 0 and s and neg(c)) if r == 0 else r < 0, o)
def key_lt(x, y):
    if isinf(x): return neg(x) and not (isinf(y) and neg(y))
    if isinf(y): return not neg(y)
    return fval(x) < fval(y)
def key_eq(x, y):
    if isinf(x) or isinf(y): return isinf(x) and isinf(y) and neg(x) == neg(y)
    return fval(x) == fval(y)
def cmp_lt(x, y): return not isnan(x) and not isnan(y) and key_lt(x, y)
def cmp_eq(x, y): return not isnan(x) and not isnan(y) and key_eq(x, y)
def cmp_le(x, y): return cmp_lt(x, y) or cmp_eq(x, y)
def res_from_int(n, o): return fin(o) and fval(o) == rnd(Fr(n)) and (n != 0 or not neg(o))
# section 6 of ieee32.rs: casts between f32 and f64
def res_widen(x32, o64):
    if isnan(x32): return isnan64(o64)
    if isinf(x32): return isinf64(o64) and neg64(o64) == neg(x32)
    return not isnan64(o64) and not isinf64(o64) and fval64(o64) == fval(x32) and neg64(o64) == neg(x32)
def res_narrow(x64, o32):
    if isnan64(x64): return isnan(o32)
    if isinf64(x64): return inf_res(o32, neg64(x64))
    return rounded(fval64(x64), neg64(x64), o32)
def trunc_ok(v, n): return (n <= v < n + 1) if v >= 0 else (n - 1 < v <= n)
def res_to_int(x, n, lo, hi):
    if isnan(x): return n == 0
    if isinf(x): return n == (lo if neg(x) else hi)
    v = fval(x)
    if v >= hi + 1: return n == hi
    if v <= lo - 1: return n == lo
    return trunc_ok(v, n)
RANGES = {"i64": (-2**63, 2**63 - 1), "i32": (-2**31, 2**31 - 1), "u64": (0, 2**64 - 1), "u32": (0, 2**32 - 1), "usize": (0, 2**64 - 1)}

# ---------------------------------------------------------------- part A: hardware vs section 3
fails, counts = {}, {}
def check(name, ok, info):
    counts[name] = counts.get(name, 0) + 1
    if not ok and name not in fails: fails[name] = info

def part_a(n):
    here = os.path.dirname(os.path.abspath(__file__))
    out = subprocess.run([os.path.join(here, "gen32" if F32 else "gen"), str(n)], capture_output=True, text=True, check=True).stdout
    H = lambda s: int(s, 16)
    for line in out.splitlines():
        t = line.split(); op = t[0]
        if op in ("add", "sub", "mul", "div"):
            x, y, o = map(H, t[1:])
            check(f"4a {op}", {"add": res_add, "sub": res_sub, "mul": res_mul, "div": res_div}[op](x, y, o), line)
        elif op in ("neg", "abs", "sqrt"):
            x, o = map(H, t[1:])
            check(f"4a {op}", {"neg": res_neg, "abs": res_abs, "sqrt": res_sqrt}[op](x, o), line)
        elif op == "fma":
            a, b, c, o = map(H, t[1:]); check("4a fma (mul_add)", res_fma(a, b, c, o), line)
        elif op == "cmp":
            x, y = H(t[1]), H(t[2]); bits = [c == "1" for c in t[3]]
            want = [cmp_eq(x, y), not cmp_eq(x, y), cmp_lt(x, y), cmp_le(x, y), cmp_lt(y, x), cmp_le(y, x)]
            for nm, g, w in zip(["==", "!=", "<", "<=", ">", ">="], bits, want): check(f"4a cmp {nm}", g == w, line)
        elif op == "wid":
            check("6 f32 as f64 (exact)", res_widen(H(t[1]), H(t[2])), line)
        elif op == "nar":
            check("6 f64 as f32 (rounded)", res_narrow(H(t[1]), H(t[2])), line)
        elif op.startswith("f"):
            check(f"4a {op[1:]} as {NAME}", res_from_int(int(t[1]), H(t[2])), line)
        elif op.startswith("t"):
            lo, hi = RANGES[op[1:]]; check(f"4a {NAME} as {op[1:]}", res_to_int(H(t[1]), int(t[2]), lo, hi), line)

# ---------------------------------------------------------------- part B: facts about the format
def rand_float(rng):
    k = rng.random()
    if k < 0.3: return rng.getrandbits(W)
    if k < 0.6: return rng.getrandbits(1) << (W - 1) | rng.randint(0, EMASK - 1) << MB | rng.getrandbits(MB)  # any finite exponent
    if k < 0.8: return b_of(float(HW(rng.uniform(-1e6, 1e6))))
    return rng.getrandbits(1) << (W - 1) | rng.randint(0, 3) << MB | rng.getrandbits(MB)  # subnormal / tiny
def exact_hw(r):
    """hardware rounding of r, when that can be computed with one rounding (r exact in f64)"""
    if not F32: return Fr(float(r))  # Fraction -> float is one correct rounding
    if Fr(float(r)) != r: return None  # f32: only when float(r) is exact, to avoid double rounding
    return Fr(float(HW(float(r))))
def part_b(n):
    rng = random.Random(7)
    for i in range(n):
        x, y = rand_float(rng), rand_float(rng)
        if not (fin(x) and fin(y)): continue
        X, Y = fval(x), fval(y)
        check("1 fval(bits) == true value", X == Fr(f_of(x)), x)
        # random reals: products, quotients, midpoints, ints, near-overflow
        mid = (X + fval(up(x))) / 2 if fin(up(x)) else X
        for r in [X * Fr(rng.randint(1, 10**9), rng.randint(1, 10**9)), mid, X * Y if abs(X * Y) < OVF else X,
                  Fr(rng.randint(-2**70, 2**70)), OVF - Fr(rng.randint(1, 10**6)) * p2(BIAS - MB - 21), (X + Y) / 3]:
            if abs(r) >= OVF: continue
            s = rne_set(r)
            check("4b rne exists", len(s) > 0, r)
            check("4b rne unique (one value)", len({fval(f) for f in s}) == 1, r)
            v = rnd(r)
            h = exact_hw(r)
            if h is not None and abs(r) <= MAXF: check("4b rnd matches hardware rounding", v == h, r)
            if abs(r) >= TINY: check("4b spacing |rnd(r)-r| <= u/(1+u)|r| (normal)", abs(v - r) <= UT * abs(r), r)
            else: check("4b spacing |rnd(r)-r| <= eta (subnormal)", abs(v - r) <= ETA, r)
        k = rng.randint(-2**(MB + 1), 2**(MB + 1))
        check("4b grid: k*2^minsub is a float (|k|<=2^(p))", fval(b_of(float(k * p2(MINSUB)))) == k * p2(MINSUB), k)
        check("4b on grid: fval*2^-minsub is an integer", (X * p2(-MINSUB)).denominator == 1, x)
        z = b_of(math.copysign(float(X), -1.0 if neg(x) else 1.0))
        check("4b value+sign determine the float", z == x, x)
        check("4b |fval| <= MAXF", abs(X) <= MAXF, x)
        with np.errstate(all="ignore"):
            if abs(2 * X) <= MAXF: check("4b doubling exact", Fr(float(HW(2) * hw(x))) == 2 * X, x)
            if 0 <= Y <= 2 * X and X <= 2 * Y:
                check("4b Sterbenz", Fr(float(hw(x) - hw(y))) == X - Y, (x, y))
            if X >= 0 and X <= MAXF:
                check("4b sqrt rne exists + unique", rnd_sqrt(X) is not None, x)
            n_ = rng.randint(-2**(MB + 1), 2**(MB + 1))
            check("4b integers up to 2^p are floats", Fr(float(HW(n_))) == n_, n_)
            if abs(X) <= MAXF / 4 and abs(Y) <= MAXF / 4:
                a_, b_ = hw(x), hw(y)
                s_ = a_ + b_; bb = s_ - a_; e_ = (a_ - (s_ - bb)) + (b_ - bb)
                check("4b TwoSum: s + e == a + b exactly", all(map(math.isfinite, (s_, bb, s_ - bb, a_ - (s_ - bb), b_ - bb, e_))) and Fr(float(s_)) + Fr(float(e_)) == X + Y, (x, y))
    # Sterbenz needs close pairs: generate them directly
    for i in range(n // 4):
        x = rand_float(rng)
        if not fin(x) or fval(x) <= 0: continue
        with np.errstate(all="ignore"):
            yv = hw(x) * HW(rng.uniform(0.5, 2.0))
        y = bits_hw(yv)
        if fin(y) and 0 <= fval(y) <= 2 * fval(x) and fval(x) <= 2 * fval(y):
            check("4b Sterbenz", Fr(float(hw(x) - hw(y))) == fval(x) - fval(y), (x, y))

# ---------------------------------------------------------------- part C: negative controls (must be caught)
def B(v): return bits_hw(HW(v))
def part_c():
    caught = {}
    one_plus = HW(1.0) + HW(float(U * Fr(3, 2)))  # 1 + 1.5u rounds UP to 1 + 2u
    caught["round-toward-zero instead of nearest"] = not res_add(B(1.0), B(float(U * Fr(3, 2))), B(1.0))
    caught["+0 for -0 + -0"] = not res_add(B(-0.0), B(-0.0), B(0.0))
    x = next(float(i) for i in range(1, 100) if HW(i) * HW(0.1) != HW(i) / HW(10.0))  # an x where they differ
    caught["x*0.1 == x/10"] = not res_mul(B(x), B(0.1), bits_hw(HW(x) / HW(10.0)))
    caught["sqrt(-0) = +0"] = not res_sqrt(B(-0.0), B(0.0))
    caught["fma as two roundings"] = not res_fma(B(0.1), B(10.0), B(-1.0), bits_hw(HW(0.1) * HW(10.0) - HW(1.0)))
    caught["NaN < 1 is true"] = cmp_lt(B(float("nan")), B(1.0)) is False
    caught[f"(-2.7 as i64) == -3 (floor)"] = not res_to_int(B(-2.7), -3, *RANGES["i64"])
    if F32:
        caught["f64 as f32 truncates"] = not res_narrow(0x3FF0000010000000 | 0xFFFFFFF, 0x3F800000)  # 1 + (just under 1 ulp32): must round up
    return caught

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    n = int(args[0]) if args else 20000
    print(f"format: {NAME}")
    part_a(n); part_b(n)
    for k in sorted(counts):
        print(("FAIL " if k in fails else "ok   ") + f"{k:55s} {counts[k]:>8} cases" + (f"   first failure: {fails[k]}" if k in fails else ""))
    c = part_c()
    for k, v in c.items():
        print(("ok   " if v else "FAIL ") + f"control rejected: {k}")
    print("ALL OK" if not fails and all(c.values()) else "PROBLEMS FOUND")
