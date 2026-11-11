//! BUG: never terminates for x == 0 (and needs more than @unwind iterations otherwise).
/// @unwind 8
pub fn steps(x: u32) -> u32 { let mut n = 0; let mut y = x; while y != 1 { y = if y % 2 == 0 { y / 2 } else { y.wrapping_mul(3).wrapping_add(1) }; n += 1; } n }
