use vstd::prelude::*;
verus! {
trait Score { fn score(&self) -> u32; }
fn get(x: &dyn Score) -> u32 { x.score() }
fn main() {}
} // verus!
