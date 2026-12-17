use vstd::prelude::*;
verus! {
#[cfg(target_arch = "aarch64")]
fn f() -> u32 { 1 }
#[cfg(not(target_arch = "aarch64"))]
fn f() -> u32 { 2 }
fn main() {}
} // verus!
