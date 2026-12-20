use vstd::prelude::*;
#[path = "fmodel_r.rs"]
mod fmodel;
use fmodel::*;
verus! {

pub open spec fn sabs(a: f64, b: f64, c: f64) -> real { rabs(fval(a)) + rabs(fval(b)) + rabs(fval(c)) }
pub open spec fn exact3(a: f64, b: f64, c: f64) -> real { fval(a) + fval(b) + fval(c) }
pub open spec fn ok3(a: f64, b: f64, c: f64) -> bool {
    fin(a) && fin(b) && fin(c) && rabs(fval(a)) <= MAXF() / (8 as real) && rabs(fval(b)) <= MAXF() / (8 as real) && rabs(fval(c)) <= MAXF() / (8 as real)
}

/// two chained rounded additions: x+y rounded, then + z rounded, error <= 2u(|x|+|y|+|z|)
proof fn chain2(x: real, y: real, z: real, s: real, r: real, ut: real, u: real)
    requires
        (0 as real) < ut, ut <= u, ut == u / ((1 as real) + u), (0 as real) < u, u <= (1 as real) / (1024 as real),
        rabs(s - (x + y)) <= ut * rabs(x + y),
        rabs(r - (s + z)) <= ut * rabs(s + z),
    ensures rabs(r - (x + y + z)) <= (2 as real) * u * (rabs(x) + rabs(y) + rabs(z)),
{
    let a = rabs(x) + rabs(y) + rabs(z);
    assert(rabs(x + y) <= rabs(x) + rabs(y));
    assert(rabs(s + z) <= rabs(s - (x + y)) + rabs(x + y) + rabs(z));
    // ut*(2+ut) <= 2u
    assert(ut * ((2 as real) + ut) <= (2 as real) * u) by (nonlinear_arith)
        requires ut == u / ((1 as real) + u), (0 as real) < u;
    assert(rabs(r - (x + y + z)) <= ut * rabs(x + y) + ut * (ut * rabs(x + y) + rabs(x + y) + rabs(z))) by (nonlinear_arith)
        requires rabs(s - (x + y)) <= ut * rabs(x + y), rabs(r - (s + z)) <= ut * rabs(s + z),
            rabs(s + z) <= rabs(s - (x + y)) + rabs(x + y) + rabs(z), (0 as real) < ut;
    assert(ut * rabs(x + y) + ut * (ut * rabs(x + y) + rabs(x + y) + rabs(z)) <= (2 as real) * u * a) by (nonlinear_arith)
        requires rabs(x + y) <= rabs(x) + rabs(y), a == rabs(x) + rabs(y) + rabs(z), ut * ((2 as real) + ut) <= (2 as real) * u,
            (0 as real) < ut, ut <= u, (0 as real) <= rabs(z);
}

proof fn range2(x: f64, y: f64, s: f64)
    requires fin(x), fin(y), rabs(fval(x)) <= MAXF() / (8 as real), rabs(fval(y)) <= MAXF() / (8 as real), fin(s), fval(s) == rnd(fval(x) + fval(y)),
    ensures rabs(fval(s)) <= MAXF() / (2 as real),
{
    lemma_consts();
    axiom_rnd_err_sum(x, y);
    let (m, u, xs, v) = (MAXF(), U(), fval(x) + fval(y), fval(s));
    assert(rabs(v) <= m / (2 as real)) by (nonlinear_arith)
        requires rabs(v - xs) <= u * rabs(xs), rabs(xs) <= rabs(fval(x)) + rabs(fval(y)), rabs(fval(x)) <= m / (8 as real), rabs(fval(y)) <= m / (8 as real),
            (0 as real) < u, u <= (1 as real) / (1024 as real), m > (0 as real);
}

pub fn sum3_left(a: f64, b: f64, c: f64) -> (r: f64)
    requires ok3(a, b, c),
    ensures fin(r), rabs(fval(r) - exact3(a, b, c)) <= (2 as real) * U() * sabs(a, b, c),
{
    proof { lemma_consts(); }
    let s = a + b;
    proof { axiom_add(a, b, s); range2(a, b, s); }
    let r = s + c;
    proof {
        assert(rabs(fval(s) + fval(c)) <= MAXF()) by (nonlinear_arith) requires rabs(fval(s)) <= MAXF() / (2 as real), rabs(fval(c)) <= MAXF() / (8 as real), MAXF() > (0 as real);
        axiom_add(s, c, r);
        axiom_rnd_err_sum(a, b); axiom_rnd_err_sum(s, c);
        reveal(UT);
        chain2(fval(a), fval(b), fval(c), fval(s), fval(r), UT(), U());
    }
    r
}

pub fn sum3_right(a: f64, b: f64, c: f64) -> (r: f64)
    requires ok3(a, b, c),
    ensures fin(r), rabs(fval(r) - exact3(a, b, c)) <= (2 as real) * U() * sabs(a, b, c),
{
    proof { lemma_consts(); }
    let s = b + c;
    proof { axiom_add(b, c, s); range2(b, c, s); }
    let r = a + s;
    proof {
        assert(rabs(fval(a) + fval(s)) <= MAXF()) by (nonlinear_arith) requires rabs(fval(s)) <= MAXF() / (2 as real), rabs(fval(a)) <= MAXF() / (8 as real), MAXF() > (0 as real);
        axiom_add(a, s, r);
        axiom_rnd_err_sum(b, c); axiom_rnd_err_sum(a, s);
        reveal(UT);
        // a + (b+c): same shape with the chain reordered (s + a)
        assert(fval(a) + fval(s) == fval(s) + fval(a));
        chain2(fval(b), fval(c), fval(a), fval(s), fval(r), UT(), U());
    }
    r
}

} // verus!
