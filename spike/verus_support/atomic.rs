use vstd::prelude::*;
verus! {
use std::sync::atomic::{AtomicU64, Ordering};
fn f(a: &AtomicU64) -> u64 { let x = a.load(Ordering::Acquire); x / 2 }
fn main() {}
} // verus!
