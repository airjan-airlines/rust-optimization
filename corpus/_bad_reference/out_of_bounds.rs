//! BUG: reads buf[3] without checking the length. The sanity proof must reject this reference.
/// @bound buf 8
pub fn fourth(buf: &[u8]) -> u8 { buf[3] }
