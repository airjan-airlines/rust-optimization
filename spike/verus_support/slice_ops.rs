use vstd::prelude::*;
verus! {
fn f(a: &mut [u8], b: &[u8]) requires old(a).len() == b.len(), b.len() >= 2 {
    a.copy_from_slice(b); a.swap(0, 1); a.reverse(); a.sort_unstable();
}
fn main() {}
} // verus!
