// MUST FAIL: the sum starts at -0.0 (an empty sum is not +0.0), and reordering changes floats.
#[path = "ieee64.rs"] pub mod vopt_ieee64;
use vstd::prelude::*;
use vopt_ieee64::*;
verus! {
broadcast use group_ieee64;
pub fn empty_pos() -> (s: f64) ensures same(s, 0.0f64) {
    let v: [f64; 0] = [];
    v.iter().sum::<f64>()
}
pub fn reordered(a: f64, b: f64, c: f64) -> (s: f64) ensures same(s, fadd(a, fadd(b, c))) {
    let v = [a, b, c];
    v.iter().sum::<f64>()
}
}
