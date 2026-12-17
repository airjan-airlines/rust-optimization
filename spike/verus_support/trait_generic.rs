use vstd::prelude::*;
verus! {
pub trait Score { spec fn spec_score(&self) -> u32; fn score(&self) -> (r: u32) ensures r == self.spec_score(); }
pub struct A { pub v: u32 }
impl Score for A { open spec fn spec_score(&self) -> u32 { self.v } fn score(&self) -> (r: u32) { self.v } }
fn best<T: Score>(x: &T, y: &T) -> (r: u32) ensures r == if x.spec_score() >= y.spec_score() { x.spec_score() } else { y.spec_score() } {
    let a = x.score(); let b = y.score(); if a >= b { a } else { b }
}
fn main() {}
} // verus!
