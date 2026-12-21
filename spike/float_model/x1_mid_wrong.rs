use vstd::prelude::*;
#[path = "ieee64.rs"]
mod ieee64;
use ieee64::*;
verus! {
broadcast use group_ieee64;

/// WRONG candidate: halving each term first rounds differently
/// (a = b = 5e-324 gives 0 instead of 5e-324; a = b = f64::MAX gives MAX instead of inf)
pub fn mid_wrong(a: f64, b: f64) -> (r: f64)
    ensures same(r, fdiv(fadd(a, b), 2.0f64)),
{
    a * 0.5 + b * 0.5
}

} // verus!
