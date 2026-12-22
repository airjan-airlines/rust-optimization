//! Tests the trusted Iterator::sum rule (ieee64.rs section 4a, fsum_seq) on this machine:
//! `.sum()` over f64/f32 items, by value, by reference and through `.map`, gives the same bits
//! as adding left to right from -0.0 (NaN results: both NaN). Lengths 0..64, random and edge
//! values (±0, ±inf, NaN payloads, subnormals, huge values), 200k sequences per type.
//! Build: rustc -O validate_sum.rs && ./validate_sum
use std::hint::black_box as bb;
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn f64(&mut self) -> f64 { match self.next() % 5 { 0 => f64::from_bits(self.next()), 1 => (self.next() % 2000) as f64 / 100.0 - 10.0,
        2 => [0.0, -0.0, 1.0, -1.0, f64::INFINITY, f64::NEG_INFINITY, f64::MAX, -f64::MAX, 1e-310, -1e-310, f64::NAN][(self.next() % 11) as usize],
        3 => -0.0, _ => (self.next() % 7) as f64 * 1e300 } }
    fn f32(&mut self) -> f32 { match self.next() % 5 { 0 => f32::from_bits(self.next() as u32), 1 => (self.next() % 2000) as f32 / 100.0 - 10.0,
        2 => [0.0, -0.0, 1.0, -1.0, f32::INFINITY, f32::NEG_INFINITY, f32::MAX, -f32::MAX, 1e-40, -1e-40, f32::NAN][(self.next() % 11) as usize],
        3 => -0.0, _ => (self.next() % 7) as f32 * 1e37 } }
}
fn same64(a: f64, b: f64) -> bool { (a.is_nan() && b.is_nan()) || a.to_bits() == b.to_bits() }
fn same32(a: f32, b: f32) -> bool { (a.is_nan() && b.is_nan()) || a.to_bits() == b.to_bits() }
fn main() {
    let mut r = Rng(7); let mut bad = 0; let n = 200_000;
    for _ in 0..n {
        let len = (r.next() % 65) as usize;
        let a: Vec<f64> = (0..len).map(|_| r.f64()).collect();
        let mut m = -0.0f64; for &x in &a { m = bb(m) + x; }
        let mut msq = -0.0f64; for &x in &a { msq = bb(msq) + x * x; }
        let s_val: f64 = bb(a.clone()).into_iter().sum();
        let s_ref: f64 = bb(&a).iter().sum();
        let s_map: f64 = bb(&a).iter().map(|&x| x * x).sum();
        if !same64(s_val, m) || !same64(s_ref, m) || !same64(s_map, msq) { bad += 1; if bad < 5 { eprintln!("f64 mismatch {:?}", a); } }
        let b: Vec<f32> = (0..len).map(|_| r.f32()).collect();
        let mut m = -0.0f32; for &x in &b { m = bb(m) + x; }
        let mut msq = -0.0f32; for &x in &b { msq = bb(msq) + x * x; }
        let s_val: f32 = bb(b.clone()).into_iter().sum();
        let s_ref: f32 = bb(&b).iter().sum();
        let s_map: f32 = bb(&b).iter().map(|&x| x * x).sum();
        if !same32(s_val, m) || !same32(s_ref, m) || !same32(s_map, msq) { bad += 1; if bad < 5 { eprintln!("f32 mismatch {:?}", b); } }
    }
    let e: [f64; 0] = []; let e32: [f32; 0] = [];
    let z: f64 = e.iter().sum(); let z32: f32 = e32.iter().sum();
    if z.to_bits() != (-0.0f64).to_bits() || z32.to_bits() != (-0.0f32).to_bits() { bad += 1; eprintln!("empty sum is not -0.0"); }
    println!("{}: {} sequences per type, {} mismatches", if bad == 0 { "ALL OK" } else { "FAIL" }, n, bad);
    std::process::exit(if bad == 0 { 0 } else { 1 });
}
