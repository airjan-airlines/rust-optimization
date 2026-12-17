use vstd::prelude::*;
verus! {
spec fn sf(n: nat) -> nat decreases n { if n == 0 { 0 } else { sf((n - 1) as nat) + 1 } }
proof fn lem(n: nat) ensures sf(n) == n decreases n { if n > 0 { lem((n - 1) as nat); } }
fn r(n: u32) -> (o: u32) ensures o == sf(n as nat) decreases n { proof { lem(n as nat); } if n == 0 { 0 } else { proof { lem((n - 1) as nat); } r(n - 1) + 1 } }
fn main() {}
} // verus!
