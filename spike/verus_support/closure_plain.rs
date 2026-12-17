use vstd::prelude::*;
verus! {
fn f(y: u8) -> (r: u16) ensures r == y as u16 + 1 {
    let g = |x: u8| -> (z: u16) ensures z == x as u16 + 1 { x as u16 + 1 };
    g(y)
}
fn main() {}
} // verus!
