use vstd::prelude::*;
verus! {
fn first_plus(a: &[u8]) -> Option<u16> { let x = a.first()?; Some(*x as u16 + 1) }
fn map_opt(o: Option<u8>) -> Option<u16> { o.map(|x: u8| x as u16) }
fn main() {}
} // verus!
