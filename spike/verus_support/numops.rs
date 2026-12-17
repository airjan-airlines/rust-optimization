use vstd::prelude::*;
verus! {
fn f(x: u32, y: u32) -> u32 {
    let a = x.wrapping_add(y); let b = a.rotate_left(5); let c = b.count_ones(); let d = x.leading_zeros();
    let e = x.saturating_add(y); let g = match x.checked_add(y) { Some(v) => v, None => 0 };
    a ^ b ^ c ^ d ^ e ^ g
}
fn main() {}
} // verus!
