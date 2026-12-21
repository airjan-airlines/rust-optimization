//! Runs every f32 operation the model covers (plus f32 <-> f64 casts) on random + edge inputs,
//! prints input/output bits. Usage: gen32 N  > cases.txt
use std::hint::black_box as bb;
struct R(u64);
impl R {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn unit(&mut self) -> f32 { (self.next() >> 40) as f32 / (1u64 << 24) as f32 }
    fn f(&mut self) -> f32 {
        const EDGE: [f32; 16] = [0.0, -0.0, 1.0, -1.0, 2.0, 0.5, f32::INFINITY, f32::NEG_INFINITY, f32::NAN,
            f32::MAX, f32::MIN, f32::MIN_POSITIVE, 1e-45, -1e-45, 1e38, 0.1];
        match self.next() % 10 {
            0 => EDGE[(self.next() % 16) as usize],
            1 | 2 => f32::from_bits(self.next() as u32),
            3 | 4 => { let e = (self.next() % 278) as i32 - 149; let s = if self.next() & 1 == 1 { -1.0 } else { 1.0 }; s * self.unit() * 2f32.powi(e.min(127)) * if e > 127 { 2.0 } else { 1.0 } }
            5 | 6 => (self.unit() - 0.5) * 2e6,
            7 => ((self.next() as i64) >> (self.next() % 64)) as f32,
            8 => (self.unit() - 0.5) * 2f32.powi(-120),
            _ => (self.unit() - 0.5) * 2f32.powi(120) * 512.0,
        }
    }
    fn near(&mut self, x: f32) -> f32 { if self.next() % 3 == 0 && x.is_finite() { x * (0.5 + 1.5 * self.unit()) } else { self.f() } }
    fn f64(&mut self) -> f64 {
        match self.next() % 4 {
            0 => f64::from_bits(self.next()),
            1 => self.f() as f64 * (1.0 + (self.unit() as f64 - 0.5) * 1e-6), // near an f32, incl. near overflow / subnormal
            2 => { let x = self.f() as f64; let y = self.f() as f64; (x + y) / 2.0 } // f32 midpoints: ties
            _ => (self.unit() as f64 - 0.5) * 2f64.powi((self.next() % 400) as i32 - 200),
        }
    }
}
fn h(x: f32) -> String { format!("{:08x}", x.to_bits()) }
fn h64(x: f64) -> String { format!("{:016x}", x.to_bits()) }
fn main() {
    let n: usize = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(10000);
    let mut r = R(0x9E3779B97F4A7C15);
    for _ in 0..n {
        let a = r.f(); let b = r.near(a); let c = r.f();
        println!("add {} {} {}", h(a), h(b), h(bb(a) + bb(b)));
        println!("sub {} {} {}", h(a), h(b), h(bb(a) - bb(b)));
        println!("mul {} {} {}", h(a), h(b), h(bb(a) * bb(b)));
        println!("div {} {} {}", h(a), h(b), h(bb(a) / bb(b)));
        println!("neg {} {}", h(a), h(-bb(a)));
        println!("abs {} {}", h(a), h(bb(a).abs()));
        println!("sqrt {} {}", h(a), h(bb(a).sqrt()));
        println!("fma {} {} {} {}", h(a), h(b), h(c), h(bb(a).mul_add(bb(b), bb(c))));
        let (x, y) = (bb(a), bb(b));
        println!("cmp {} {} {}{}{}{}{}{}", h(a), h(b), (x == y) as u8, (x != y) as u8, (x < y) as u8, (x <= y) as u8, (x > y) as u8, (x >= y) as u8);
        let i = r.next() as i64 >> (r.next() % 64);
        println!("fi64 {} {}", i, h(bb(i) as f32));
        println!("fi32 {} {}", i as i32, h(bb(i as i32) as f32));
        println!("fu64 {} {}", i as u64, h(bb(i as u64) as f32));
        println!("fu32 {} {}", i as u32, h(bb(i as u32) as f32));
        println!("fusize {} {}", i as u64 as usize, h(bb(i as u64 as usize) as f32));
        let z = if r.next() % 2 == 0 { a } else { (r.unit() - 0.5) * 2f32.powi((r.next() % 70) as i32) };
        println!("ti64 {} {}", h(z), bb(z) as i64);
        println!("ti32 {} {}", h(z), bb(z) as i32);
        println!("tu64 {} {}", h(z), bb(z) as u64);
        println!("tu32 {} {}", h(z), bb(z) as u32);
        println!("tusize {} {}", h(z), bb(z) as usize);
        println!("wid {} {}", h(a), h64(bb(a) as f64));
        let d = r.f64();
        println!("nar {} {}", h64(d), h(bb(d) as f32));
    }
}
