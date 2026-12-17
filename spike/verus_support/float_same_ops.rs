use vstd::prelude::*;
verus! {
fn f1(x: f64, y: f64) -> (r: f64) { x * y + x * y }
fn f2(x: f64, y: f64) -> (r: f64) { let t = x * y; t + t }
fn eq(x: f64, y: f64) { let a = f1(x, y); let b = f2(x, y); }
fn main() {}
} // verus!
