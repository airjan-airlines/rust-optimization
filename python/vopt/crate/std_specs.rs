// vopt: reviewed specifications for std functions vstd does not specify (TRUSTED).
//
// Verus cannot verify a call to a std function that has no spec. Each entry below states what
// the function does, as an unproved assumption, so it is kept small, conservative (preconditions
// at least as strong as the real function's) and reviewed by a human. Results whose verified
// code calls one of these are labeled with it. Neither the model nor the agents may add entries.
//
// Review log:
// - i64::rem_euclid — 2026-12-11. Rust: panics if rhs == 0 or on overflow (MIN, -1); for
//   rhs > 0 returns the r with 0 <= r < rhs and x == q*rhs + r. Verus `%` on int is Euclidean,
//   the same meaning vstd uses for checked_rem_euclid. We require rhs > 0 (stricter than Rust).
#![allow(unused_imports)]
use vstd::prelude::*;

verus! {

pub assume_specification[<i64>::rem_euclid](x: i64, rhs: i64) -> (r: i64)
    requires
        rhs > 0,
    ensures
        r as int == (x as int) % (rhs as int),
;

} // verus!
