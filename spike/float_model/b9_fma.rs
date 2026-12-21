use vstd::prelude::*;
#[path = "ieee64.rs"]
mod ieee64;
use ieee64::*;
verus! {
broadcast use group_ieee64;

pub open spec fn ok(a: f64, b: f64, c: f64) -> bool {
    fin(a) && fin(b) && fin(c) && rabs(fval(a) * fval(b)) <= MAXF() / (4 as real) && rabs(fval(c)) <= MAXF() / (4 as real)
}
pub open spec fn exact(a: f64, b: f64, c: f64) -> real { fval(a) * fval(b) + fval(c) }
pub open spec fn bound(a: f64, b: f64, c: f64) -> real {
    (3 as real) * U() * (rabs(fval(a) * fval(b)) + rabs(fval(c))) + (2 as real) * ETA()
}

/// original: two roundings
pub fn mad_plain(a: f64, b: f64, c: f64) -> (r: f64)
    requires ok(a, b, c),
    ensures fin(r), rabs(fval(r) - exact(a, b, c)) <= bound(a, b, c),
{
    let p = a * b;
    proof {
        lemma_consts();
        assert(MAXF() / (4 as real) <= MAXF()) by (nonlinear_arith) requires MAXF() > (0 as real);
        lemma_mul(a, b, p);
        lemma_rnd_err(fval(a) * fval(b));
        let (q, ab, u, e, m) = (fval(p), fval(a) * fval(b), U(), ETA(), MAXF());
        assert(rabs(q + fval(c)) <= m) by (nonlinear_arith)
            requires rabs(q - ab) <= u * rabs(ab) + e, rabs(ab) <= m / (4 as real), rabs(fval(c)) <= m / (4 as real),
                (0 as real) < u, u <= (1 as real) / (1024 as real), (0 as real) < e, e <= (1 as real), m >= (9007199254740991 as real);
    }
    let r = p + c;
    proof {
        lemma_add(p, c, r);
        lemma_rnd_err_add(p, c);
        let (q, ab, u, e, cv, rv) = (fval(p), fval(a) * fval(b), U(), ETA(), fval(c), fval(r));
        assert(rabs(rv - (ab + cv)) <= (3 as real) * u * (rabs(ab) + rabs(cv)) + (2 as real) * e) by (nonlinear_arith)
            requires rabs(q - ab) <= u * rabs(ab) + e, rabs(rv - (q + cv)) <= u * rabs(q + cv),
                (0 as real) < u, u <= (1 as real) / (1024 as real), (0 as real) < e;
    }
    r
}

/// candidate: fused multiply-add, one rounding (faster on FMA hardware, and more accurate)
pub fn mad_fused(a: f64, b: f64, c: f64) -> (r: f64)
    requires ok(a, b, c),
    ensures fin(r), rabs(fval(r) - exact(a, b, c)) <= bound(a, b, c),
{
    let r = a.mul_add(b, c);
    proof {
        lemma_consts();
        let (ab, cv, u, e, m) = (fval(a) * fval(b), fval(c), U(), ETA(), MAXF());
        assert(rabs(ab + cv) <= m) by (nonlinear_arith) requires rabs(ab) <= m / (4 as real), rabs(cv) <= m / (4 as real), m > (0 as real);
        lemma_fma(a, b, c, r);
        lemma_rnd_err(ab + cv);
        assert(rabs(fval(r) - (ab + cv)) <= (3 as real) * u * (rabs(ab) + rabs(cv)) + (2 as real) * e) by (nonlinear_arith)
            requires rabs(fval(r) - (ab + cv)) <= u * rabs(ab + cv) + e, (0 as real) < u, (0 as real) < e;
    }
    r
}

} // verus!
