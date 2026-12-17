use vstd::prelude::*;
verus! {
fn doubled(a: &[u8]) -> (r: Vec<u16>) ensures r@.len() == a@.len(), forall|i: int| 0 <= i < a@.len() ==> r@[i] == 2 * a@[i] {
    a.iter().map(|x: &u8| -> (y: u16) ensures y == 2 * *x { (*x as u16) * 2 }).collect()
}
fn main() {}
} // verus!
