use vstd::prelude::*;
verus! {
fn zero_all(a: &mut [u8]) ensures forall|i: int| 0 <= i < final(a)@.len() ==> final(a)@[i] == 0 {
    for x in iter: a.iter_mut() invariant true { *x = 0; }
}
fn main() {}
} // verus!
