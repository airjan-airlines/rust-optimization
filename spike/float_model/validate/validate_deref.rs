//! Checks the one trusted fact behind `vopt_deref_f64/f32`: std's float ops on references
//! (`&a op b`, `a op &b`, `&a op &b`, `-&a`, `a op= &b`) give the same bits as the ops on values,
//! for + - * / % on f64 and f32, on edge and random bit patterns (NaN payloads included).
//! Equal means the IEEE model's `same`: identical bits, or both NaN (Rust does not fix the sign or
//! payload of a NaN result, and the model never claims one).
//! Run: rustc -O validate_deref.rs -o /tmp/vd && /tmp/vd
use std::hint::black_box as bb;
macro_rules! check { ($t:ty, $a:expr, $b:expr) => {{
    let (a, b): ($t, $t) = ($a, $b);
    let (ra, rb) = (bb(&a), bb(&b));
    for (x, y) in [
        (ra + b, a + b), (a + rb, a + b), (ra + rb, a + b),
        (ra - b, a - b), (a - rb, a - b), (ra - rb, a - b),
        (ra * b, a * b), (a * rb, a * b), (ra * rb, a * b),
        (ra / b, a / b), (a / rb, a / b), (ra / rb, a / b),
        (ra % b, a % b), (a % rb, a % b), (ra % rb, a % b),
        (-ra, -a),
    ] { assert!(same(x, y), "{a:?} {b:?}: {x:?} vs {y:?}"); }
    let mut c = a; c += rb; assert!(same(c, a + b));
    let mut c = a; c -= rb; assert!(same(c, a - b));
    let mut c = a; c *= rb; assert!(same(c, a * b));
    let mut c = a; c /= rb; assert!(same(c, a / b));
    let mut c = a; c %= rb; assert!(same(c, a % b));
}}; }
trait Same { fn same_as(self, o: Self) -> bool; }
impl Same for f64 { fn same_as(self, o: f64) -> bool { (self.is_nan() && o.is_nan()) || self.to_bits() == o.to_bits() } }
impl Same for f32 { fn same_as(self, o: f32) -> bool { (self.is_nan() && o.is_nan()) || self.to_bits() == o.to_bits() } }
fn same<T: Same>(a: T, b: T) -> bool { a.same_as(b) }
fn main() {
    let mut s = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    let edges64 = [0u64, 1 << 63, 0x7ff0 << 48, 0xfff0 << 48, 0x7ff8 << 48, 0x7ff0_0000_0000_0001, 0xfff8_0000_0000_0123, 1, 0x000f_ffff_ffff_ffff, 0x3ff0 << 48, 0x7fef_ffff_ffff_ffff];
    let mut n = 0u64;
    for &a in &edges64 { for &b in &edges64 { check!(f64, f64::from_bits(a), f64::from_bits(b)); check!(f32, f32::from_bits((a >> 32) as u32), f32::from_bits((b >> 32) as u32)); n += 1; } }
    for _ in 0..2_000_000 { let (a, b) = (next(), next()); check!(f64, f64::from_bits(a), f64::from_bits(b)); check!(f32, f32::from_bits(a as u32), f32::from_bits(b as u32)); n += 1; }
    println!("ok: {n} f64 + {n} f32 operand pairs, 21 reference forms each");
}
