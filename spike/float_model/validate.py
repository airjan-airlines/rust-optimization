"""Test every candidate rounding axiom against this machine's IEEE f64 arithmetic.
Exact values via fractions.Fraction (exact for any finite float). Python floats are IEEE
binary64 with round-to-nearest-even, the same hardware ops Rust uses on this machine."""
import math, random, struct, sys
from fractions import Fraction as Fr

U = Fr(1, 2**53)
UT = U / (1 + U)               # tighter relative bound (Knuth / Jeannerod-Rump)
ETA = Fr(1, 2**1075)
MAXF = Fr((2**53 - 1) * 2**971)

def fval_bits(x):
    """Transcription of fmodel.rs `fval` (from bits) - must equal Fraction(x)."""
    b = struct.unpack("<Q", struct.pack("<d", x))[0]
    e = (b >> 52) & 0x7ff; m = b & ((1 << 52) - 1)
    mag = Fr(m) * Fr(1, 2**1074) if e == 0 else Fr(m + 2**52) * (Fr(2) ** (e - 1075))
    return -mag if b >> 63 else mag

def rnd_x():
    k = random.random()
    if k < 0.15: return random.choice([0.0, -0.0, 1.0, -1.0, 2.0, 0.5, 5e-324, -5e-324, 2.2250738585072014e-308, 1.7976931348623157e308, -1.7976931348623157e308])
    if k < 0.35: return struct.unpack("<d", struct.pack("<Q", random.getrandbits(64)))[0]   # any bit pattern
    if k < 0.55: return math.ldexp(random.random() * random.choice([1, -1]), random.randint(-1074, 1023))
    if k < 0.75: return random.uniform(-1e6, 1e6)
    if k < 0.9: return float(random.randint(-2**60, 2**60))
    return random.uniform(-1, 1) * 2.0 ** random.randint(-1060, -1000)   # near subnormal

def fin(x): return math.isfinite(x)
fails = {}
def check(name, cond, info):
    if not cond:
        fails.setdefault(name, info)

N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
random.seed(1)
for i in range(N):
    x, y = rnd_x(), rnd_x()
    if fin(x):
        check("fval_bits == exact", fval_bits(x) == Fr(x), x)
    if not (fin(x) and fin(y)): continue
    X, Y = Fr(x), Fr(y)
    # sometimes make y close to x (Sterbenz / cancellation cases)
    if i % 5 == 0 and x != 0 and fin(x):
        y2 = x * random.uniform(0.5, 2.0)
        if fin(y2): y = y2; Y = Fr(y)
    for op, f, exact in [("add", lambda a, b: a + b, X + Y), ("sub", lambda a, b: a - b, X - Y),
                         ("mul", lambda a, b: a * b, X * Y),
                         ("div", lambda a, b: a / b if b != 0 else None, X / Y if Y != 0 else None)]:
        if exact is None: continue
        try: o = f(x, y)
        except (OverflowError, ZeroDivisionError): continue
        if o is None: continue
        if abs(exact) <= MAXF:
            if op in ("add", "sub"): check(f"{op}: |exact|<=MAXF => finite", fin(o), (x, y))
        if not fin(o): continue
        O = Fr(o); err = abs(O - exact)
        absterm = 0 if op in ("add", "sub") else ETA
        check(f"M0 {op}: err <= u|r| + eta", err <= U * abs(exact) + absterm, (x, y))
        check(f"M1 {op}: err <= u/(1+u)|r| + eta", err <= UT * abs(exact) + absterm, (x, y))
        check(f"CONTROL(must FAIL) {op}: err <= u/2|r|", err <= U / 2 * abs(exact) + absterm, (x, y))
        if op in ("mul", "div") and o == 0:
            check(f"M2 {op}: zero result sign = xor of signs", math.copysign(1, o) == math.copysign(1, x) * math.copysign(1, y), (x, y))
        check(f"M2 {op}: representable result is exact", (O == exact) if (abs(exact) <= MAXF and Fr(float(exact)) == exact) else True, (x, y))
        # monotonicity: compare with a nearby exact value's rounding is implied by correct rounding; test fl(r) between floor/ceil
    if fin(x) and fin(y) and x > 0 and y > 0 and y / 2 <= x <= 2 * y:
        check("M2 Sterbenz: y/2<=x<=2y => x-y exact", Fr(x - y) == X - Y, (x, y))
    # power of two scaling
    k = random.randint(-60, 60)
    s = 2.0 ** k
    o = x * s
    if fin(o) and o != 0 and abs(Fr(x) * Fr(s)) >= Fr(2.2250738585072014e-308):
        check("M2 pow2 scale (normal result) exact", Fr(o) == X * Fr(s), (x, k))
    # TwoSum error-free transformation
    if abs(X) + abs(Y) < MAXF / 4:
        s_ = x + y; bb = s_ - x; e_ = (x - (s_ - bb)) + (y - bb)
        if fin(s_) and fin(e_):
            check("M3 TwoSum: s+e == x+y exactly", Fr(s_) + Fr(e_) == X + Y, (x, y))
    # integers below 2^53 add exactly
    a, b = float(random.randint(-2**52, 2**52)), float(random.randint(-2**52, 2**52))
    if abs(a + b) <= 2**53:
        check("M2 small ints add exactly", Fr(a + b) == Fr(a) + Fr(b), (a, b))
# ---- rounding-function model (fmodel_r.rs). Python's float(Fraction) is correctly rounded
# (round-half-even), so it is exactly `rnd` for |r| <= MAXF.
def rnd(r): return Fr(float(r))
random.seed(2)
for i in range(N // 2):
    x, y = rnd_x(), rnd_x()
    if not (fin(x) and fin(y)): continue
    X, Y = Fr(x), Fr(y)
    for op, o, exact in [("add", x + y, X + Y), ("sub", x - y, X - Y), ("mul", x * y, X * Y)] + ([("div", x / y, X / Y)] if y != 0 else []):
        if abs(exact) <= MAXF:
            check(f"R {op}: result == rnd(exact) (and finite)", fin(o) and Fr(o) == rnd(exact), (x, y))
            if fin(o) and Fr(o) != 0 and o != 0:
                pass
    r1, r2 = sorted([X * Y, X + Y]) if abs(X * Y) <= MAXF and abs(X + Y) <= MAXF else (X, X)
    check("R rnd monotone", rnd(r1) <= rnd(r2), (x, y))
    if abs(X) <= MAXF:
        check("R rnd(-r) == -rnd(r)", rnd(-X * Fr(3, 7)) == -rnd(X * Fr(3, 7)), x)
        check("R rnd(fval(z)) == fval(z)", rnd(X) == X, x)
        check("R |fval(finite)| <= MAXF", abs(X) <= MAXF, x)
    if abs(2 * X) <= MAXF:
        check("R rnd(2x) == 2x", rnd(2 * X) == 2 * X, x)
    if x > 0 and y > 0 and Y / 2 <= X <= 2 * Y:
        check("R Sterbenz rnd(x-y) == x-y", rnd(X - Y) == X - Y, (x, y))
    # equal nonzero value => equal bits
    z = float(X)
    if X != 0:
        check("R val_eq: same nonzero value => same bits", struct.pack("<d", z) == struct.pack("<d", x), x)
    r = X * Fr(random.randint(1, 10**6), random.randint(1, 10**6))
    if abs(r) <= MAXF:
        e = abs(rnd(r) - r)
        check("R rnd err <= u|r| + eta", e <= U * abs(r) + ETA, (x,))
        check("R rnd err <= u/(1+u)|r| + eta", e <= UT * abs(r) + ETA, (x,))
    if abs(X + Y) <= MAXF:
        check("R sum err <= u/(1+u)|x+y| (no eta)", abs(rnd(X + Y) - (X + Y)) <= UT * abs(X + Y), (x, y))
names = [n for n in ["R add: result == rnd(exact) (and finite)", "R sub: result == rnd(exact) (and finite)", "R mul: result == rnd(exact) (and finite)", "R div: result == rnd(exact) (and finite)", "R rnd monotone", "R rnd(-r) == -rnd(r)", "R rnd(fval(z)) == fval(z)", "R |fval(finite)| <= MAXF", "R rnd(2x) == 2x", "R Sterbenz rnd(x-y) == x-y", "R val_eq: same nonzero value => same bits", "R rnd err <= u|r| + eta", "R rnd err <= u/(1+u)|r| + eta", "R sum err <= u/(1+u)|x+y| (no eta)"]] + [f"CONTROL(must FAIL) {op}: err <= u/2|r|" for op in ("add", "sub", "mul", "div")] + [f"M2 {op}: zero result sign = xor of signs" for op in ("mul", "div")] + ["fval_bits == exact", "add: |exact|<=MAXF => finite", "sub: |exact|<=MAXF => finite"] + [f"{m} {op}: {t}" for m, t in [("M0", "err <= u|r| + eta"), ("M1", "err <= u/(1+u)|r| + eta"), ("M2", "representable result is exact")] for op in ("add", "sub", "mul", "div")] + ["M2 Sterbenz: y/2<=x<=2y => x-y exact", "M2 pow2 scale (normal result) exact", "M3 TwoSum: s+e == x+y exactly", "M2 small ints add exactly"]
for n in names:
    print(("FAIL " if n in fails else "ok   ") + n + (f"   counterexample: {fails[n]}" if n in fails else ""))
print(f"{N} samples")
