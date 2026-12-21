"""Check every trusted item of ieee64.rs against this machine.

Part A (section 4a): `gen` (Rust, -O) runs each operation on random + edge inputs. For each case we
compute what ieee64.rs section 3 says the result must be, using a transcription of its definitions
(exact Fraction arithmetic; rounding is OUR nearest-even search, not Python's float()), and compare
bits (NaN: only "is NaN" is required).
Part B (section 4b): the facts about binary64 numbers, on random and edge values.
Part C: negative controls - deliberately wrong rules must be caught.

Usage: python3 validate_ieee.py [N]   (needs ./gen built from gen.rs)
"""
import math, random, struct, subprocess, sys, os
from fractions import Fraction as Fr

def f_of(b): return struct.unpack("<d", struct.pack("<Q", b))[0]
def b_of(x): return struct.unpack("<Q", struct.pack("<d", x))[0]

# ---------------------------------------------------------------- section 1 (transcribed)
SIGN = 1 << 63
def fexp(b): return (b >> 52) & 0x7ff
def fman(b): return b & ((1 << 52) - 1)
def neg(b): return b >= SIGN
def isnan(b): return (b & ~SIGN) > 0x7ff0000000000000
def isinf(b): return (b & ~SIGN) == 0x7ff0000000000000
def fin(b): return (b & ~SIGN) < 0x7ff0000000000000
def even(b): return fman(b) % 2 == 0
def p2(e): return Fr(2) ** e
def fval(b):
    e, m = fexp(b), fman(b)
    mag = Fr(m) * p2(-1074) if e == 0 else Fr(m + 2**52) * p2(e - 1075)
    return -mag if neg(b) else mag
U = Fr(1, 2**53); UT = U / (1 + U); ETA = p2(-1075); TINY = p2(-1022)
MAXF = (2**53 - 1) * p2(971); OVF = p2(1024) - p2(970)
def is_zero(b): return fin(b) and fval(b) == 0

# ---------------------------------------------------------------- section 2 (transcribed)
def up(b):   # next float toward +inf (finite domain)
    x = f_of(b); return b_of(math.nextafter(x, math.inf))
def down(b): x = f_of(b); return b_of(math.nextafter(x, -math.inf))
def candidates(guess_b):
    c = {guess_b}
    for _ in range(2):
        c |= {up(x) for x in c if fin(x)} | {down(x) for x in c if fin(x)}
    return [x for x in c if fin(x)]
def rne_set(r, guess):
    """all floats f with rne(r, f), searched among neighbours of a guess (they are adjacent)."""
    cs = candidates(b_of(guess))
    d = min(abs(fval(f) - r) for f in cs)
    near = [f for f in cs if abs(fval(f) - r) == d]
    vals = {fval(f) for f in near}
    return [f for f in near if len(vals) == 1 or even(f)]
def rnd(r):
    s = rne_set(r, float(r) if abs(r) <= MAXF else math.copysign(1.7976931348623157e308, r))
    vals = {fval(f) for f in s}
    assert len(vals) == 1, ("rne not unique", r, vals)
    return vals.pop()
def rnd_sqrt(v):
    g = math.sqrt(float(v)) if v > 0 else 0.0
    cs = [f for f in candidates(b_of(g)) if fval(f) >= 0]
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
def res_abs(x, o): return o == x & ~SIGN & (2**64 - 1)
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
    out = subprocess.run([os.path.join(here, "gen"), str(n)], capture_output=True, text=True, check=True).stdout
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
        elif op.startswith("f"):
            check(f"4a {op[1:]} as f64", res_from_int(int(t[1]), H(t[2])), line)
        elif op.startswith("t"):
            lo, hi = RANGES[op[1:]]; check(f"4a f64 as {op[1:]}", res_to_int(H(t[1]), int(t[2]), lo, hi), line)

# ---------------------------------------------------------------- part B: facts about binary64
def rand_float(rng):
    k = rng.random()
    if k < 0.3: b = rng.getrandbits(64)
    elif k < 0.6: b = b_of(math.ldexp(rng.random() * rng.choice([1, -1]), rng.randint(-1074, 1024)))
    elif k < 0.8: b = b_of(rng.uniform(-1e6, 1e6))
    else: b = b_of(rng.uniform(-1, 1) * 2.0 ** rng.randint(-1074, -1000))
    return b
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
                  Fr(rng.randint(-2**70, 2**70)), OVF - Fr(rng.randint(1, 10**6)) * p2(950), (X + Y) / 3]:
            if abs(r) >= OVF: continue
            s = rne_set(r, float(r) if abs(r) <= MAXF else math.copysign(1.7976931348623157e308, r))
            check("4b rne exists", len(s) > 0, r)
            check("4b rne unique (one value)", len({fval(f) for f in s}) == 1, r)
            v = rnd(r)
            check("4b rnd matches hardware rounding of Fraction", v == Fr(float(r)), r)
            if abs(r) >= TINY: check("4b spacing |rnd(r)-r| <= u/(1+u)|r| (normal)", abs(v - r) <= UT * abs(r), r)
            else: check("4b spacing |rnd(r)-r| <= 2^-1075 (subnormal)", abs(v - r) <= ETA, r)
        k = rng.randint(-2**53, 2**53)
        check("4b grid: k*2^-1074 is a float (|k|<=2^53)", Fr(f_of(b_of(float(k * p2(-1074))))) == k * p2(-1074), k)
        check("4b on grid: fval*2^1074 is an integer", (X * p2(1074)).denominator == 1, x)
        z = b_of(math.copysign(float(X), -1.0 if neg(x) else 1.0))
        check("4b value+sign determine the float", z == x, x)
        check("4b |fval| <= MAXF", abs(X) <= MAXF, x)
        if abs(2 * X) <= MAXF: check("4b doubling exact", Fr(2 * f_of(x)) == 2 * X, x)
        if 0 <= Y <= 2 * X and X <= 2 * Y:
            check("4b Sterbenz", Fr(f_of(x) - f_of(y)) == X - Y, (x, y))
        if X >= 0 and X <= MAXF:
            check("4b sqrt rne exists + unique", rnd_sqrt(X) is not None, x)
        n_ = rng.randint(-2**53, 2**53)
        check("4b integers up to 2^53 are floats", Fr(float(n_)) == n_, n_)
        if abs(X) <= MAXF / 4 and abs(Y) <= MAXF / 4:
            a_, b_ = f_of(x), f_of(y)
            s_ = a_ + b_; bb = s_ - a_; e_ = (a_ - (s_ - bb)) + (b_ - bb)
            check("4b TwoSum: s + e == a + b exactly", all(map(math.isfinite, (s_, bb, s_ - bb, a_ - (s_ - bb), b_ - bb, e_))) and Fr(s_) + Fr(e_) == X + Y, (x, y))
    # Sterbenz needs close pairs: generate them directly
    for i in range(n // 4):
        x = rand_float(rng)
        if not fin(x) or fval(x) <= 0: continue
        y = b_of(f_of(x) * rng.uniform(0.5, 2.0))
        if fin(y) and 0 <= fval(y) <= 2 * fval(x) and fval(x) <= 2 * fval(y):
            check("4b Sterbenz", Fr(f_of(x) - f_of(y)) == fval(x) - fval(y), (x, y))

# ---------------------------------------------------------------- part C: negative controls (must be caught)
def part_c():
    caught = {}
    caught["round-toward-zero instead of nearest"] = any(not res_add(b_of(1.0), b_of(2.0 ** -53 * 1.5), b_of(1.0)) for _ in [0])
    caught["+0 for -0 + -0"] = not res_add(b_of(-0.0), b_of(-0.0), b_of(0.0))
    caught["x*0.1 == x/10"] = not res_mul(b_of(3.0), b_of(0.1), b_of(3.0 / 10.0))
    caught["sqrt(-0) = +0"] = not res_sqrt(b_of(-0.0), b_of(0.0))
    caught["fma as two roundings"] = not res_fma(b_of(0.1), b_of(10.0), b_of(-1.0), b_of(0.1 * 10.0 - 1.0))
    caught["NaN < 1 is true"] = cmp_lt(b_of(float("nan")), b_of(1.0)) is False
    caught["(-2.7 as i64) == -3 (floor)"] = not res_to_int(b_of(-2.7), -3, *RANGES["i64"])
    return caught

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    part_a(n); part_b(n)
    for k in sorted(counts):
        print(("FAIL " if k in fails else "ok   ") + f"{k:55s} {counts[k]:>8} cases" + (f"   first failure: {fails[k]}" if k in fails else ""))
    for k, v in part_c().items():
        print(("ok   " if v else "FAIL ") + f"control rejected: {k}")
    print("ALL OK" if not fails and all(part_c().values()) else "PROBLEMS FOUND")
