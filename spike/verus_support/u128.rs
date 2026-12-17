use vstd::prelude::*;
verus! {
fn mulhi(x: u64, y: u64) -> (r: u64) {
    ((x as u128 * y as u128) >> 64) as u64
}
fn add128(x: u128, y: u128) -> (r: u128) requires x < 1000, y < 1000 ensures r == x + y { x + y }
fn main() {}
} // verus!
