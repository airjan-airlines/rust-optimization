pub fn sum(v: Vec<u32>) -> u32 { let mut s = 0u32; for x in v { s = s.wrapping_add(x); } s }
