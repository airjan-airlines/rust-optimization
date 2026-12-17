use vstd::prelude::*;
verus! {
pub trait Score { spec fn spec_score(&self) -> u32; fn score(&self) -> (r: u32) ensures r == self.spec_score(); }
fn twice(x: &dyn Score) -> (r: (u32, u32)) ensures r.0 == r.1 { (x.score(), x.score()) }
fn main() {}
} // verus!
