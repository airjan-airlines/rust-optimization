fn helper(x: u32) -> u32 { if x == 0 { 0 } else { 1 + helper(x / 2) } }
pub fn log2(x: u32) -> u32 { helper(x) }
