// Must FAIL: the model knows nothing about exp, so exp(x) == exp(x + 0.0) for x = -0.0 ... and
// exp(a+b) vs exp(a)*exp(b) are not provable.
#[path = "ieee64.rs"] pub mod vopt_ieee64;
use vstd::prelude::*;
use vopt_ieee64::*;
verus! {
broadcast use group_ieee64;
pub fn wrong(a: f64, b: f64) -> (r: f64) ensures same(r, fexp(fadd(a, b))) { a.exp() * b.exp() }
pub fn wrong2(x: f64) -> (r: f64) ensures !isnan(x) ==> fval(r) > (0 as real) { x.exp() }
}
