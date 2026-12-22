// Black-box library functions: unchanged calls on equal inputs give equal outputs.
#[path = "ieee64.rs"] pub mod vopt_ieee64;
#[path = "ieee32.rs"] pub mod vopt_ieee32;
use vopt_ieee32::*;
use vstd::prelude::*;
use vopt_ieee64::*;
verus! {
broadcast use group_ieee64, group_ieee32;

pub fn softplus(x: f64, y: f64) -> (r: f64) ensures same(r, fadd(fexp(fadd(x, y)), 1.0f64)) {
    (x + y).exp() + 1.0
}
// a + b reordered as b + a, then an unchanged exp: same result
pub fn softplus_swapped(x: f64, y: f64) -> (r: f64) ensures same(r, fadd(fexp(fadd(x, y)), 1.0f64)) {
    proof { lemma_add_comm(x, y); }
    (y + x).exp() + 1.0
}
pub fn pw(x: f64, n: i32) -> (r: f64) ensures same(r, fpowi(x, n)) { x.powi(n) }
pub fn mx(x: f64, y: f64) -> (r: f64) ensures !isnan(x) && !isnan(y) && cmp_lt(x, y) ==> r == y { x.max(y) }
pub fn ignore_nan(n: f64, y: f64) -> (r: f64) requires isnan(n) ensures !isnan(y) ==> r == y { n.max(y) }
// f32 too
pub fn tanh_sum(a: f32, b: f32) -> (r: f32) ensures same32(r, ftanh32(fadd32(a, b))) { { proof { lemma_add_comm32(a, b); } (b + a).tanh() } }
}
