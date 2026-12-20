use vstd::prelude::*;
#[path = "fmodel_r.rs"]
mod fmodel;
use fmodel::*;
verus! {

pub open spec fn sum(s: Seq<f64>, i: int) -> real decreases i, { if i <= 0 { 0 as real } else { sum(s, i - 1) + fval(s[i - 1]) } }
pub open spec fn sab(s: Seq<f64>, i: int) -> real decreases i, { if i <= 0 { 0 as real } else { sab(s, i - 1) + rabs(fval(s[i - 1])) } }
/// sums over even / odd indices below i
pub open spec fn sum_p(s: Seq<f64>, i: int, p: int) -> real decreases i, { if i <= 0 { 0 as real } else { sum_p(s, i - 1, p) + if (i - 1) % 2 == p { fval(s[i - 1]) } else { 0 as real } } }
pub open spec fn sab_p(s: Seq<f64>, i: int, p: int) -> real decreases i, { if i <= 0 { 0 as real } else { sab_p(s, i - 1, p) + if (i - 1) % 2 == p { rabs(fval(s[i - 1])) } else { 0 as real } } }

pub open spec fn BND() -> real { MAXF() / (16777216 as real) }   // MAXF / 2^24
pub open spec fn ok(s: Seq<f64>) -> bool {
    s.len() <= 1048576 && forall|k: int| 0 <= k < s.len() ==> fin(#[trigger] s[k]) && rabs(fval(s[k])) <= BND()
}

proof fn lemma_sab(s: Seq<f64>, i: int)
    requires ok(s), 0 <= i <= s.len(),
    ensures (0 as real) <= sab(s, i), sab(s, i) <= (i as real) * BND(), rabs(sum(s, i)) <= sab(s, i),
    decreases i,
{
    if i > 0 {
        lemma_sab(s, i - 1);
        assert(rabs(fval(s[i - 1])) <= BND());
        assert(((i - 1) as real) * BND() + BND() == (i as real) * BND()) by (nonlinear_arith);
        assert(sab(s, i) == sab(s, i - 1) + rabs(fval(s[i - 1])));
        assert(sum(s, i) == sum(s, i - 1) + fval(s[i - 1]));
    } else {
        assert((i as real) * BND() == (0 as real)) by (nonlinear_arith) requires i == 0;
    }
}

proof fn lemma_split(s: Seq<f64>, i: int)
    requires 0 <= i,
    ensures sum(s, i) == sum_p(s, i, 0) + sum_p(s, i, 1), sab(s, i) == sab_p(s, i, 0) + sab_p(s, i, 1),
        (0 as real) <= sab_p(s, i, 0), (0 as real) <= sab_p(s, i, 1),
    decreases i,
{
    if i > 0 { lemma_split(s, i - 1); }
}

/// one rounded accumulation step keeps |acc - S| <= 2 k u A  (needs k u <= 1/2)
proof fn step(acc: real, x: real, r: real, S: real, A: real, k: int, u: real)
    requires
        (0 as real) < u, (k as real) * u <= (1 as real) / (2 as real), k >= 0, (0 as real) <= A,
        rabs(acc - S) <= (2 as real) * (k as real) * u * A, rabs(S) <= A,
        rabs(r - (acc + x)) <= u * rabs(acc + x),
    ensures rabs(r - (S + x)) <= (2 as real) * ((k + 1) as real) * u * (A + rabs(x)),
{
    let e = rabs(acc - S);
    assert(rabs(acc + x) <= A + e + rabs(x));
    assert(rabs(r - (S + x)) <= e + u * (A + e + rabs(x))) by (nonlinear_arith)
        requires rabs(r - (acc + x)) <= u * rabs(acc + x), rabs(acc + x) <= A + e + rabs(x), e == rabs(acc - S), (0 as real) < u;
    assert(e + u * (A + e + rabs(x)) <= (2 as real) * ((k + 1) as real) * u * (A + rabs(x))) by (nonlinear_arith)
        requires e <= (2 as real) * (k as real) * u * A, (k as real) * u <= (1 as real) / (2 as real), (0 as real) < u, (0 as real) <= A, k >= 0, (0 as real) <= e;
}

proof fn ranges(k: int)
    requires 0 <= k <= 1048576,
    ensures (k as real) * U() <= (1 as real) / (2 as real),
        (3 as real) * (k as real) * BND() <= MAXF() / (2 as real),
{
    lemma_consts();
    assert((9007199254740992 as real) * U() == (1 as real)) by { reveal(U); }
    assert((k as real) * U() <= (1 as real) / (2 as real)) by (nonlinear_arith)
        requires (k as real) <= (1048576 as real), (9007199254740992 as real) * U() == (1 as real), (0 as real) < U();
    assert((3 as real) * (k as real) * BND() <= MAXF() / (2 as real)) by (nonlinear_arith) requires (k as real) <= (1048576 as real), BND() == MAXF() / (16777216 as real), MAXF() > (0 as real), (0 as real) <= (k as real);
}

pub fn sum_seq(v: &[f64]) -> (r: f64)
    requires ok(v@),
    ensures fin(r), rabs(fval(r) - sum(v@, v@.len() as int)) <= (2 as real) * (v@.len() as real) * U() * sab(v@, v@.len() as int),
{
    let mut acc = 0.0f64;
    let mut i: usize = 0;
    proof { lit_zero(); lemma_consts(); }
    while i < v.len()
        invariant
            ok(v@), 0 <= i <= v@.len(), fin(acc),
            rabs(fval(acc) - sum(v@, i as int)) <= (2 as real) * (i as real) * U() * sab(v@, i as int),
        decreases v@.len() - i,
    {
        let x = v[i];
        proof {
            lemma_sab(v@, i as int); ranges(i as int); ranges(v@.len() as int); lemma_consts();
            assert(fin(x) && rabs(fval(x)) <= BND());
            let e = rabs(fval(acc) - sum(v@, i as int));
            assert(rabs(fval(acc) + fval(x)) <= MAXF()) by (nonlinear_arith)
                requires e == rabs(fval(acc) - sum(v@, i as int)), e <= (2 as real) * (i as real) * U() * sab(v@, i as int), (i as real) * U() <= (1 as real) / (2 as real),
                    rabs(sum(v@, i as int)) <= sab(v@, i as int), sab(v@, i as int) <= (i as real) * BND(), rabs(fval(x)) <= BND(),
                    (3 as real) * (i as real) * BND() <= MAXF() / (2 as real), (0 as real) <= sab(v@, i as int), (0 as real) < U(), BND() > (0 as real), MAXF() > (0 as real), (i as real) >= (0 as real);
        }
        let n = acc + x;
        proof {
            axiom_add(acc, x, n);
            axiom_rnd_err_sum(acc, x);
            step(fval(acc), fval(x), fval(n), sum(v@, i as int), sab(v@, i as int), i as int, U());
            assert(sum(v@, i + 1) == sum(v@, i as int) + fval(v@[i as int]));
            assert(sab(v@, i + 1) == sab(v@, i as int) + rabs(fval(v@[i as int])));
        }
        acc = n;
        i += 1;
    }
    acc
}

proof fn lemma_p_unfold(s: Seq<f64>, i: int, p: int)
    requires 0 <= i, 0 <= p <= 1,
    ensures sum_p(s, i + 1, p) == sum_p(s, i, p) + if i % 2 == p { fval(s[i]) } else { 0 as real },
        sab_p(s, i + 1, p) == sab_p(s, i, p) + if i % 2 == p { rabs(fval(s[i])) } else { 0 as real },
{}

proof fn lemma_sab_p(s: Seq<f64>, i: int, p: int)
    requires 0 <= i, 0 <= p <= 1,
    ensures rabs(sum_p(s, i, p)) <= sab_p(s, i, p), (0 as real) <= sab_p(s, i, p),
    decreases i,
{
    if i > 0 { lemma_sab_p(s, i - 1, p); }
}

/// combine the two accumulators: errors e0 <= 2 k0 u A0, e1 <= 2 k1 u A1, k0, k1 <= (n+1)/2, n >= 2
proof fn combine(a0: real, a1: real, r: real, S0: real, S1: real, A0: real, A1: real, k0: int, k1: int, n: int, u: real)
    requires
        (0 as real) < u, (n as real) * u <= (1 as real) / (2 as real), n >= 2, 0 <= k0, 0 <= k1, 2 * k0 <= n + 1, 2 * k1 <= n + 1,
        (0 as real) <= A0, (0 as real) <= A1, rabs(S0) <= A0, rabs(S1) <= A1,
        rabs(a0 - S0) <= (2 as real) * (k0 as real) * u * A0,
        rabs(a1 - S1) <= (2 as real) * (k1 as real) * u * A1,
        rabs(r - (a0 + a1)) <= u * rabs(a0 + a1),
    ensures rabs(r - (S0 + S1)) <= (2 as real) * (n as real) * u * (A0 + A1),
{
    let (e0, e1) = (rabs(a0 - S0), rabs(a1 - S1));
    assert(rabs(a0 + a1) <= A0 + A1 + e0 + e1);
    let K = (n + 1) / 2;
    assert(e0 <= (2 as real) * (K as real) * u * A0) by (nonlinear_arith) requires e0 <= (2 as real) * (k0 as real) * u * A0, k0 <= K, (0 as real) < u, (0 as real) <= A0;
    assert(e1 <= (2 as real) * (K as real) * u * A1) by (nonlinear_arith) requires e1 <= (2 as real) * (k1 as real) * u * A1, k1 <= K, (0 as real) < u, (0 as real) <= A1;
    assert(rabs(r - (S0 + S1)) <= e0 + e1 + u * (A0 + A1 + e0 + e1)) by (nonlinear_arith)
        requires rabs(r - (a0 + a1)) <= u * rabs(a0 + a1), rabs(a0 + a1) <= A0 + A1 + e0 + e1, e0 == rabs(a0 - S0), e1 == rabs(a1 - S1), (0 as real) < u;
    assert(e0 + e1 + u * (A0 + A1 + e0 + e1) <= (2 as real) * (n as real) * u * (A0 + A1)) by (nonlinear_arith)
        requires e0 <= (2 as real) * (K as real) * u * A0, e1 <= (2 as real) * (K as real) * u * A1, 2 * K <= n + 1, n >= 2, (n as real) * u <= (1 as real) / (2 as real),
            (0 as real) < u, (0 as real) <= A0, (0 as real) <= A1, (0 as real) <= e0, (0 as real) <= e1, K >= 0;
}

/// candidate: two accumulators (even / odd indices), combined at the end
pub fn sum_two(v: &[f64]) -> (r: f64)
    requires ok(v@),
    ensures fin(r), rabs(fval(r) - sum(v@, v@.len() as int)) <= (2 as real) * (v@.len() as real) * U() * sab(v@, v@.len() as int),
{
    let n = v.len();
    let mut a0 = 0.0f64;
    let mut a1 = 0.0f64;
    let mut i: usize = 0;
    proof { lit_zero(); lemma_consts(); }
    while i < n
        invariant
            ok(v@), n == v@.len(), 0 <= i <= n, fin(a0), fin(a1),
            rabs(fval(a0) - sum_p(v@, i as int, 0)) <= (2 as real) * (((i + 1) / 2) as real) * U() * sab_p(v@, i as int, 0),
            rabs(fval(a1) - sum_p(v@, i as int, 1)) <= (2 as real) * ((i / 2) as real) * U() * sab_p(v@, i as int, 1),
            sab_p(v@, i as int, 0) <= (i as real) * BND(), sab_p(v@, i as int, 1) <= (i as real) * BND(),
        decreases n - i,
    {
        let x = v[i];
        proof {
            ranges(i as int); ranges(n as int); lemma_consts();
            lemma_sab_p(v@, i as int, 0); lemma_sab_p(v@, i as int, 1);
            lemma_p_unfold(v@, i as int, 0); lemma_p_unfold(v@, i as int, 1);
            assert(fin(x) && rabs(fval(x)) <= BND());
            assert(((i + 1) as real) * BND() == (i as real) * BND() + BND()) by (nonlinear_arith);
        }
        if i % 2 == 0 {
            proof {
                let k = (i + 1) / 2;
                assert((9007199254740992 as real) * U() == (1 as real)) by { reveal(U); }
                let e = rabs(fval(a0) - sum_p(v@, i as int, 0));
                assert((k as real) * U() <= (1 as real) / (2 as real)) by (nonlinear_arith) requires (i as real) * U() <= (1 as real) / (2 as real), k <= i + 1, (0 as real) < U(), k >= 0, i <= 1048576, (9007199254740992 as real) * U() == (1 as real);
                assert(rabs(fval(a0) + fval(x)) <= MAXF()) by (nonlinear_arith)
                    requires e == rabs(fval(a0) - sum_p(v@, i as int, 0)), e <= (2 as real) * (k as real) * U() * sab_p(v@, i as int, 0), (k as real) * U() <= (1 as real) / (2 as real),
                        rabs(sum_p(v@, i as int, 0)) <= sab_p(v@, i as int, 0), sab_p(v@, i as int, 0) <= (i as real) * BND(), rabs(fval(x)) <= BND(),
                        (3 as real) * (i as real) * BND() <= MAXF() / (2 as real), (0 as real) <= sab_p(v@, i as int, 0), (0 as real) < U(), BND() > (0 as real), MAXF() > (0 as real), (i as real) >= (0 as real);
            }
            let t = a0 + x;
            proof {
                axiom_add(a0, x, t); axiom_rnd_err_sum(a0, x);
                step(fval(a0), fval(x), fval(t), sum_p(v@, i as int, 0), sab_p(v@, i as int, 0), ((i + 1) / 2) as int, U());
                assert((i + 2) / 2 == (i + 1) / 2 + 1);
                assert((i + 1) / 2 == i / 2);
            }
            a0 = t;
        } else {
            proof {
                let k = i / 2;
                let e = rabs(fval(a1) - sum_p(v@, i as int, 1));
                assert((k as real) * U() <= (1 as real) / (2 as real)) by (nonlinear_arith) requires (i as real) * U() <= (1 as real) / (2 as real), k <= i, (0 as real) < U(), k >= 0;
                assert(rabs(fval(a1) + fval(x)) <= MAXF()) by (nonlinear_arith)
                    requires e == rabs(fval(a1) - sum_p(v@, i as int, 1)), e <= (2 as real) * (k as real) * U() * sab_p(v@, i as int, 1), (k as real) * U() <= (1 as real) / (2 as real),
                        rabs(sum_p(v@, i as int, 1)) <= sab_p(v@, i as int, 1), sab_p(v@, i as int, 1) <= (i as real) * BND(), rabs(fval(x)) <= BND(),
                        (3 as real) * (i as real) * BND() <= MAXF() / (2 as real), (0 as real) <= sab_p(v@, i as int, 1), (0 as real) < U(), BND() > (0 as real), MAXF() > (0 as real), (i as real) >= (0 as real);
            }
            let t = a1 + x;
            proof {
                axiom_add(a1, x, t); axiom_rnd_err_sum(a1, x);
                step(fval(a1), fval(x), fval(t), sum_p(v@, i as int, 1), sab_p(v@, i as int, 1), (i / 2) as int, U());
                assert((i + 1) / 2 == i / 2 + 1);
                assert((i + 2) / 2 == (i + 1) / 2);
            }
            a1 = t;
        }
        proof {
            assert(sab_p(v@, i as int, 0) + if (i as int) % 2 == 0 { rabs(fval(x)) } else { 0 as real } <= ((i + 1) as real) * BND());
            assert(sab_p(v@, i as int, 1) + if (i as int) % 2 == 1 { rabs(fval(x)) } else { 0 as real } <= ((i + 1) as real) * BND());
        }
        i += 1;
    }
    proof {
        lemma_split(v@, n as int); lemma_sab_p(v@, n as int, 0); lemma_sab_p(v@, n as int, 1); ranges(n as int); lemma_consts();
        assert(rabs(fval(a0) + fval(a1)) <= MAXF()) by {
            assert((9007199254740992 as real) * U() == (1 as real)) by { reveal(U); }
            let (e0, e1) = (rabs(fval(a0) - sum_p(v@, n as int, 0)), rabs(fval(a1) - sum_p(v@, n as int, 1)));
            assert(((n + 1) / 2) as real * U() <= (1 as real) / (2 as real)) by (nonlinear_arith) requires (n as real) * U() <= (1 as real) / (2 as real), (n + 1) / 2 <= n + 1, n <= 1048576, (9007199254740992 as real) * U() == (1 as real), (0 as real) < U();
            assert(e0 + e1 + sab_p(v@, n as int, 0) + sab_p(v@, n as int, 1) <= MAXF()) by (nonlinear_arith)
                requires e0 <= (2 as real) * (((n + 1) / 2) as real) * U() * sab_p(v@, n as int, 0), e1 <= (2 as real) * ((n / 2) as real) * U() * sab_p(v@, n as int, 1),
                    ((n + 1) / 2) as real * U() <= (1 as real) / (2 as real), n / 2 <= (n + 1) / 2, (0 as real) < U(),
                    sab_p(v@, n as int, 0) <= (n as real) * BND(), sab_p(v@, n as int, 1) <= (n as real) * BND(), (0 as real) <= sab_p(v@, n as int, 0), (0 as real) <= sab_p(v@, n as int, 1),
                    (3 as real) * (n as real) * BND() <= MAXF() / (2 as real), MAXF() > (0 as real), n >= 0;
        }
    }
    let r = a0 + a1;
    proof {
        axiom_add(a0, a1, r); axiom_rnd_err_sum(a0, a1);
        if n >= 2 {
            combine(fval(a0), fval(a1), fval(r), sum_p(v@, n as int, 0), sum_p(v@, n as int, 1), sab_p(v@, n as int, 0), sab_p(v@, n as int, 1), ((n + 1) / 2) as int, (n / 2) as int, n as int, U());
        } else {
            // n <= 1: a1 is exactly 0, so the final add is exact (representable)
            assert(sum_p(v@, n as int, 1) == (0 as real)) by { if n == 1 { lemma_p_unfold(v@, 0, 1); } }
            assert(fval(a1) == (0 as real)) by (nonlinear_arith) requires rabs(fval(a1) - sum_p(v@, n as int, 1)) <= (2 as real) * ((n / 2) as real) * U() * sab_p(v@, n as int, 1), n / 2 == 0, sum_p(v@, n as int, 1) == (0 as real);
            axiom_rnd_repr(a0);
            assert(fval(a0) + fval(a1) == fval(a0));
            assert(((n + 1) / 2) as real * U() * sab_p(v@, n as int, 0) <= (n as real) * U() * (sab_p(v@, n as int, 0) + sab_p(v@, n as int, 1))) by (nonlinear_arith)
                requires (n + 1) / 2 <= n || sab_p(v@, n as int, 0) == (0 as real), (0 as real) < U(), (0 as real) <= sab_p(v@, n as int, 0), (0 as real) <= sab_p(v@, n as int, 1), n >= 0, (n + 1) / 2 >= 0
            {
                if n == 0 { assert(sab_p(v@, 0, 0) == (0 as real)); }
            }
        }
    }
    r
}

} // verus!
