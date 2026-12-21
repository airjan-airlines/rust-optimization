use vstd::prelude::*;
#[path = "ieee64.rs"]
mod ieee64;
use ieee64::*;
verus! {
broadcast use group_ieee64;

/// error-free sum: returns (s, e) with s + e == a + b exactly (s is the ordinary float sum)
pub fn two_sum(a: f64, b: f64) -> (r: (f64, f64))
    requires fin(a), fin(b), rabs(fval(a)) <= MAXF() / (4 as real), rabs(fval(b)) <= MAXF() / (4 as real),
    ensures fin(r.0), fin(r.1), fval(r.0) + fval(r.1) == fval(a) + fval(b), same(r.0, fadd(a, b)),
{
    proof { ax_two_sum(a, b); }
    let s = a + b;
    proof { lemma_fadd(a, b, s); }
    let bb = s - a;
    proof { lemma_fsub(s, a, bb); }
    let ap = s - bb;
    proof { lemma_fsub(s, bb, ap); }
    let da = a - ap;
    proof { lemma_fsub(a, ap, da); }
    let db = b - bb;
    proof { lemma_fsub(b, bb, db); }
    let e = da + db;
    proof { lemma_fadd(da, db, e); }
    (s, e)
}

} // verus!
