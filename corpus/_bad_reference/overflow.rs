//! BUG: `x * 3` overflows for x > u32::MAX / 3. The sanity proof must reject this reference.
pub fn triple(x: u32) -> u32 { x * 3 }
