use vstd::prelude::*;
use vstd::float::*;
verus! {
proof fn lit_bits() {
    assert(0.5f64.to_bits_spec() == 0x3FE0_0000_0000_0000u64);
}
proof fn inj(x: f64, y: f64) requires x.to_bits_spec() == y.to_bits_spec() ensures x == y {}
fn add_det(x: f64, y: f64) {
    let a = x + y;
    let b = x + y;
    assert(vstd::std_specs::ops::add_ensures::<f64>(x, y, a));
}
}
