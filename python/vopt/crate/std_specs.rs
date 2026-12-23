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
// - Option::map_or, Option::map_or_else — 2026-12-23. Rust (core option.rs): `match self {
//   Some(t) => f(t), None => default }` (map_or_else calls `default()`). Written in the same form
//   as vstd's own specs for Option::map and Option::unwrap_or_else.
#![allow(unused_imports)]
use vstd::prelude::*;

verus! {

pub assume_specification[<i64>::rem_euclid](x: i64, rhs: i64) -> (r: i64)
    requires
        rhs > 0,
    ensures
        r as int == (x as int) % (rhs as int),
;

pub assume_specification<T, U, F: FnOnce(T) -> U>[ Option::<T>::map_or ](
    option: Option<T>,
    default: U,
    f: F,
) -> (res: U)
    requires
        option.is_some() ==> f.requires((option.unwrap(),)),
    ensures
        option.is_none() ==> res == default,
        option.is_some() ==> f.ensures((option.unwrap(),), res),
;

pub assume_specification<T, U, D: FnOnce() -> U, F: FnOnce(T) -> U>[ Option::<T>::map_or_else ](
    option: Option<T>,
    default: D,
    f: F,
) -> (res: U)
    requires
        option.is_none() ==> default.requires(()),
        option.is_some() ==> f.requires((option.unwrap(),)),
    ensures
        option.is_none() ==> default.ensures((), res),
        option.is_some() ==> f.ensures((option.unwrap(),), res),
;

} // verus!
