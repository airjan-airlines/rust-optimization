use vstd::prelude::*;
mod fmodel;
use fmodel::*;
verus! {

/// pure-real step: one rounded addition in a chain, with |inputs| bounded by P
proof fn real_add_step(x: real, y: real, o: real, u: real, ex: real, bx: real, P: real)
    requires
        (0 as real) < u, u <= (1 as real) / (1024 as real),
        rabs(o - (x + y)) <= u * rabs(x + y),
    ensures
        rabs(o - (x + y)) <= u * (rabs(x) + rabs(y)),
        rabs(o) <= ((1 as real) + u) * (rabs(x) + rabs(y)),
{
    assert(rabs(x + y) <= rabs(x) + rabs(y));
    assert(u * rabs(x + y) <= u * (rabs(x) + rabs(y))) by (nonlinear_arith)
        requires (0 as real) < u, rabs(x + y) <= rabs(x) + rabs(y);
    assert(rabs(o) <= rabs(x + y) + u * rabs(x + y));
    assert(rabs(x + y) + u * rabs(x + y) <= ((1 as real) + u) * (rabs(x) + rabs(y))) by (nonlinear_arith)
        requires (0 as real) < u, rabs(x + y) <= rabs(x) + rabs(y);
}

pub open spec fn S(a: f64, b: f64, c: f64) -> real { rabs(fval(a)) + rabs(fval(b)) + rabs(fval(c)) }
pub open spec fn BIG() -> real { p2(1000) }
pub open spec fn small(x: f64) -> bool { fin(x) && rabs(fval(x)) <= BIG() }

proof fn lemma_pow2_add(a: nat, b: nat)
    ensures pow2(a + b) == pow2(a) * pow2(b),
    decreases a,
{
    if a > 0 {
        let a1 = (a - 1) as nat;
        lemma_pow2_add(a1, b);
        assert((a1 + b) as nat + 1 == a + b);
        assert(pow2(a + b) == 2 * pow2((a1 + b) as nat));
        assert(pow2(a) == 2 * pow2(a1));
        let (x, y) = (pow2(a1), pow2(b));
        assert(2 * (x * y) == (2 * x) * y) by (nonlinear_arith);
    } else {
        assert(pow2(0) == 1);
        assert(a + b == b);
        assert(1 * pow2(b) == pow2(b)) by (nonlinear_arith);
    }
}

proof fn lemma_pow2_pos(n: nat)
    ensures pow2(n) >= 1,
    decreases n,
{
    if n > 0 { lemma_pow2_pos((n - 1) as nat); }
}

proof fn lemma_big()
    ensures (4 as real) * BIG() <= MAXF(), (0 as real) < BIG(),
{
    // 4 * 2^1000 = 2^31 * 2^971 <= (2^53 - 1) * 2^971
    lemma_pow2_add(2, 1000);
    lemma_pow2_add(31, 971);
    lemma_pow2_pos(971);
    lemma_pow2_pos(1000);
    assert(pow2(2) == 4) by (compute_only);
    assert(pow2(31) == 2147483648) by (compute_only);
    let (m, k) = (pow2(971), pow2(1000));
    assert(4 * k == 2147483648 * m);
    assert((4 as real) * (k as real) <= (9007199254740991 as real) * (m as real)) by (nonlinear_arith)
        requires 4 * k == 2147483648 * m, m >= 1;
}

/// both versions: within 3u * (|a|+|b|+|c|) of the exact sum
pub fn sum3_orig(a: f64, b: f64, c: f64) -> (r: f64)
    requires small(a), small(b), small(c),
    ensures fin(r), rabs(fval(r) - (fval(a) + fval(b) + fval(c))) <= (3 as real) * U() * S(a, b, c),
{
    let s = a + b;
    proof {
        lemma_u(); lemma_big();
        axiom_add_fin(a, b, s); axiom_add(a, b, s);
        real_add_step(fval(a), fval(b), fval(s), U(), 0 as real, 0 as real, BIG());
        assert(rabs(fval(s)) <= (3 as real) * BIG()) by (nonlinear_arith)
            requires rabs(fval(s)) <= ((1 as real) + U()) * (rabs(fval(a)) + rabs(fval(b))), U() <= (1 as real) / (1024 as real), (0 as real) < U(),
                rabs(fval(a)) <= BIG(), rabs(fval(b)) <= BIG(), (0 as real) < BIG();
    }
    let r = s + c;
    proof {
        axiom_add_fin(s, c, r); axiom_add(s, c, r);
        real_add_step(fval(s), fval(c), fval(r), U(), 0 as real, 0 as real, BIG());
        let (A, B, C, Sv, R, u) = (fval(a), fval(b), fval(c), fval(s), fval(r), U());
        assert(rabs(R - (A + B + C)) <= (3 as real) * u * (rabs(A) + rabs(B) + rabs(C))) by (nonlinear_arith)
            requires
                rabs(Sv - (A + B)) <= u * (rabs(A) + rabs(B)),
                rabs(R - (Sv + C)) <= u * (rabs(Sv) + rabs(C)),
                rabs(Sv) <= ((1 as real) + u) * (rabs(A) + rabs(B)),
                (0 as real) < u, u <= (1 as real) / (1024 as real);
    }
    r
}

} // verus!
