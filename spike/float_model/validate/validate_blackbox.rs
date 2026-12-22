//! Tests the trusted black-box rule (ieee64.rs section 4c) on this machine:
//!  1. NaN payloads: f(x) with x = NaN (many payloads, both signs) is NaN-or-not, and when not
//!     NaN the same value, independently of the payload; same for binary functions per argument.
//!  2. Compile-time vs run-time: reported, not required (the rule covers run-time calls only;
//!     the compiler may fold calls on constants differently, as Rust documents).
//!  3. Repeatability: f(x) twice gives the same bits.
//!  4. max/min follow res_max/res_min.
//! Build: rustc -O validate_blackbox.rs && ./validate_blackbox
use std::hint::black_box as bb;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    fn f64(&mut self) -> f64 { match self.next() % 4 { 0 => f64::from_bits(self.next()), 1 => (self.next() % 2000) as f64 / 100.0 - 10.0,
        2 => [0.0, -0.0, 1.0, -1.0, f64::INFINITY, f64::NEG_INFINITY, 0.5, 2.0, 1e-310, 710.0, -745.0][(self.next() % 11) as usize], _ => f64::from_bits(self.next()) * 1e-300 } }
    fn nan64(&mut self) -> f64 { f64::from_bits(0x7ff0_0000_0000_0000 | (self.next() & 0x000f_ffff_ffff_ffff).max(1) | (self.next() & 0x8000_0000_0000_0000)) }
    fn nan32(&mut self) -> f32 { f32::from_bits(0x7f80_0000 | ((self.next() as u32) & 0x007f_ffff).max(1) | ((self.next() as u32) & 0x8000_0000)) }
}
fn same64(a: f64, b: f64) -> bool { (a.is_nan() && b.is_nan()) || a.to_bits() == b.to_bits() }
fn same32(a: f32, b: f32) -> bool { (a.is_nan() && b.is_nan()) || a.to_bits() == b.to_bits() }

macro_rules! unary { ($($f:ident),*) => { &[$( (stringify!($f), (|x: f64| x.$f()) as fn(f64) -> f64, (|x: f32| x.$f()) as fn(f32) -> f32) ),*] } }
macro_rules! binary { ($($f:ident),*) => { &[$( (stringify!($f), (|x: f64, y: f64| x.$f(y)) as fn(f64, f64) -> f64, (|x: f32, y: f32| x.$f(y)) as fn(f32, f32) -> f32) ),*] } }

fn main() {
    let un: &[(&str, fn(f64) -> f64, fn(f32) -> f32)] = unary!(exp, exp2, exp_m1, ln, log2, log10, ln_1p, sin, cos, tan, asin, acos, atan,
        sinh, cosh, tanh, asinh, acosh, atanh, cbrt, recip, floor, ceil, round, round_ties_even, trunc, fract, signum, to_degrees, to_radians);
    let bin: &[(&str, fn(f64, f64) -> f64, fn(f32, f32) -> f32)] = binary!(powf, atan2, log, rem_euclid, div_euclid);
    let mut r = Rng(42); let mut bad = 0; let mut fold_diff = 0; let n = 100_000;
    for &(name, f, g) in un {
        let (a, b) = (f(bb(r.nan64())), g(bb(r.nan32())));
        for _ in 0..n {
            if !same64(f(bb(r.nan64())), a) { bad += 1; println!("FAIL nan payload {name} f64"); break; }
            if !same32(g(bb(r.nan32())), b) { bad += 1; println!("FAIL nan payload {name} f32"); break; }
            let x = r.f64(); if !same64(f(bb(x)), f(bb(x))) { bad += 1; println!("FAIL repeat {name}"); break; }
            let y = x as f32; if !same32(g(bb(y)), g(bb(y))) { bad += 1; println!("FAIL repeat32 {name}"); break; }
        }
    }
    for &(name, f, g) in bin {
        for _ in 0..n {
            let x = r.f64(); let (p, q) = (r.nan64(), r.nan64());
            if !same64(f(bb(p), bb(x)), f(bb(q), bb(x))) || !same64(f(bb(x), bb(p)), f(bb(x), bb(q))) { bad += 1; println!("FAIL nan payload {name} f64 x={x:e}"); break; }
            let y = x as f32; let (p, q) = (r.nan32(), r.nan32());
            if !same32(g(bb(p), bb(y)), g(bb(q), bb(y))) || !same32(g(bb(y), bb(p)), g(bb(y), bb(q))) { bad += 1; println!("FAIL nan payload {name} f32"); break; }
        }
    }
    for _ in 0..n {
        let x = r.f64(); let (p, q) = (r.nan64(), r.nan64());
        if !same64(bb(p).powi(bb(3)), bb(q).powi(bb(3))) || !same64(bb(x).powi(bb(7)), bb(x).powi(bb(7))) { bad += 1; println!("FAIL powi"); break; }
    }
    // compile-time constants vs run time (the compiler may fold calls on constants)
    macro_rules! fold { ($($e:expr),*) => {{ let mut k = 0; $( { let c: f64 = $e; k += 1; let x = bb(c);
        let pairs64: [(f64, f64); 8] = [(c.exp(), x.exp()), (c.ln(), x.ln()), (c.sin(), x.sin()), (c.cos(), x.cos()), (c.tanh(), x.tanh()), (c.powf(1.5), x.powf(bb(1.5))), (c.powi(3), x.powi(bb(3))), (c.exp2(), x.exp2())];
        for (i, (a, b)) in pairs64.iter().enumerate() { if !same64(*a, *b) { fold_diff += 1; println!("note: folded f64 const {c} fn#{i}: {a:e} vs {b:e}"); } }
        let c32 = c as f32; let x32 = bb(c32);
        let pairs32: [(f32, f32); 6] = [(c32.exp(), x32.exp()), (c32.ln(), x32.ln()), (c32.sin(), x32.sin()), (c32.tanh(), x32.tanh()), (c32.powf(1.5), x32.powf(bb(1.5))), (c32.powi(3), x32.powi(bb(3)))];
        for (i, (a, b)) in pairs32.iter().enumerate() { if !same32(*a, *b) { fold_diff += 1; println!("note: folded f32 const {c} fn#{i}: {a:e} vs {b:e}"); } }
    } )* k }} }
    let consts = fold!(0.1f64, 0.5, 1.0, 2.5, 3.14159, 10.0, 100.0, 1e-5, 0.7071067811865476, 42.42, 1e10, 7.0e-3);
    // max / min
    for _ in 0..n {
        let (x, y) = (r.f64(), r.f64());
        for (o, is_max) in [(bb(x).max(bb(y)), true), (bb(x).min(bb(y)), false)] {
            let ok = if x.is_nan() && y.is_nan() { o.is_nan() } else if x.is_nan() { o.to_bits() == y.to_bits() } else if y.is_nan() { o.to_bits() == x.to_bits() }
                else if x < y { o.to_bits() == if is_max { y } else { x }.to_bits() } else if y < x { o.to_bits() == if is_max { x } else { y }.to_bits() }
                else { o.to_bits() == x.to_bits() || o.to_bits() == y.to_bits() };
            if !ok { bad += 1; println!("FAIL max/min {x:e} {y:e}"); break; }
        }
    }
    println!("{} unary + {} binary + powi functions x {n} cases, max/min; {consts} constants folded, {fold_diff} folded results differ from run time (not covered by the rule): {}",
        un.len(), bin.len(), if bad == 0 { "ALL OK".to_string() } else { format!("{bad} FAILURES") });
}
