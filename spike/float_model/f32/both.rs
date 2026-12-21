// Test crate: both models side by side, as installed in a user crate (vopt_ieee64, vopt_ieee32).
#![allow(unused_imports)]
use vstd::prelude::*;
#[path = "../ieee64.rs"]
pub mod vopt_ieee64;
#[path = "../../../python/vopt/crate/ieee32.rs"]
pub mod vopt_ieee32;
fn main() {}
