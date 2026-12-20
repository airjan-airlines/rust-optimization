use vstd::prelude::*;
#[path = "fmodel_r.rs"]
mod fmodel;
use fmodel::*;
verus! {
pub open spec fn spec_sq2(x: f64, y: f64) -> real { rnd((2 as real) * rnd(fval(x) * fval(y))) }
pub open spec fn ok_in(x: f64, y: f64) -> bool { fin(x) && fin(y) && rabs(fval(x) * fval(y)) <= MAXF() / (4 as real) }
proof fn prod_bound(x: f64, y: f64, p: f64)
    requires ok_in(x, y), fin(p), fval(p) == rnd(fval(x) * fval(y)),
    ensures rabs((2 as real) * fval(p)) <= MAXF(), rabs(fval(p) + fval(p)) <= MAXF(),
{
    let r = fval(x) * fval(y);
    let (m, u, e, pv) = (MAXF(), U(), ETA(), fval(p));
    lemma_consts();
    axiom_rnd_err(r);
    assert(rabs((2 as real) * pv) <= m) by (nonlinear_arith)
        requires rabs(pv - r) <= u * rabs(r) + e, rabs(r) <= m / (4 as real), (0 as real) < u, u <= (1 as real) / (1024 as real),
            (0 as real) < e, e <= (1 as real), m >= (9007199254740991 as real);
}
/// original: computes x*y twice
pub fn twice(x: f64, y: f64) -> (r: f64)
    requires ok_in(x, y),
    ensures fin(r), fval(r) == spec_sq2(x, y),
{
    let a = x * y;
    let b = x * y;
    proof { axiom_fin_bound(x); axiom_fin_bound(y); assert(rabs(fval(x) * fval(y)) <= MAXF()) by (nonlinear_arith) requires rabs(fval(x) * fval(y)) <= MAXF() / (4 as real); axiom_mul(x, y, a); axiom_mul(x, y, b); prod_bound(x, y, a); }
    let r = a + b;
    proof { axiom_add(a, b, r); }
    r
}
/// candidate: common subexpression eliminated
pub fn once(x: f64, y: f64) -> (r: f64)
    requires ok_in(x, y),
    ensures fin(r), fval(r) == spec_sq2(x, y),
{
    let p = x * y;
    proof { assert(rabs(fval(x) * fval(y)) <= MAXF()) by (nonlinear_arith) requires rabs(fval(x) * fval(y)) <= MAXF() / (4 as real); axiom_mul(x, y, p); prod_bound(x, y, p); }
    let r = p + p;
    proof { axiom_add(p, p, r); }
    r
}
} // verus!
