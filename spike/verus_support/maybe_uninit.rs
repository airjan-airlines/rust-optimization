use vstd::prelude::*;
verus! {
use std::mem::MaybeUninit;
fn f() -> u32 { let m = MaybeUninit::<u32>::new(5); unsafe { m.assume_init() } }
fn main() {}
} // verus!
