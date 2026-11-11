/// @bound buf 8
pub fn first(buf: &[u8]) -> u8 { if buf.is_empty() { 0 } else { unsafe { *buf.get_unchecked(0) } } }
