//! Checks the trusted classification / bits / constant specs in ieee64.rs and ieee32.rs
//! (section 4a) against this machine: every predicate on edge and random bit patterns,
//! and every constant's bit pattern. Run: rustc -O validate_consts.rs -o /tmp/vc && /tmp/vc
fn main() {
    // bit-level definitions, exactly as the model states them
    let (sign64, inf64) = (0x8000_0000_0000_0000u64, 0x7ff0_0000_0000_0000u64);
    let (sign32, inf32) = (0x8000_0000u32, 0x7f80_0000u32);
    let mut s = 0x9E37_79B9_7F4A_7C15u64;
    let mut pats64 = vec![0, sign64, inf64, inf64 | sign64, inf64 + 1, 0x7ff8_0000_0000_0000, u64::MAX, 1, 0x000f_ffff_ffff_ffff, 0x0010_0000_0000_0000];
    for _ in 0..2_000_000 { s ^= s << 13; s ^= s >> 7; s ^= s << 17; pats64.push(s); }
    let mut n = 0u64;
    for &b in &pats64 {
        let x = f64::from_bits(b); let m = b & !sign64;
        assert_eq!(x.is_nan(), m > inf64); assert_eq!(x.is_infinite(), m == inf64);
        assert_eq!(x.is_finite(), m < inf64); assert_eq!(x.is_sign_negative(), b >= sign64);
        assert_eq!(x.is_sign_positive(), b < sign64); assert_eq!(x.to_bits(), b);
        let b32 = (b >> 32) as u32; let y = f32::from_bits(b32); let m32 = b32 & !sign32;
        assert_eq!(y.is_nan(), m32 > inf32); assert_eq!(y.is_infinite(), m32 == inf32);
        assert_eq!(y.is_finite(), m32 < inf32); assert_eq!(y.is_sign_negative(), b32 >= sign32);
        assert_eq!(y.is_sign_positive(), b32 < sign32); assert_eq!(y.to_bits(), b32);
        n += 1;
    }
    assert_eq!(f64::INFINITY.to_bits(), 0x7ff0_0000_0000_0000); assert_eq!(f64::NEG_INFINITY.to_bits(), 0xfff0_0000_0000_0000);
    assert!(f64::NAN.is_nan()); assert_eq!(f64::MAX.to_bits(), 0x7fef_ffff_ffff_ffff);
    assert_eq!(f64::MIN.to_bits(), 0xffef_ffff_ffff_ffff); assert_eq!(f64::MIN_POSITIVE.to_bits(), 0x0010_0000_0000_0000);
    assert_eq!(f64::EPSILON.to_bits(), 0x3cb0_0000_0000_0000);
    assert_eq!(f32::INFINITY.to_bits(), 0x7f80_0000); assert_eq!(f32::NEG_INFINITY.to_bits(), 0xff80_0000);
    assert!(f32::NAN.is_nan()); assert_eq!(f32::MAX.to_bits(), 0x7f7f_ffff);
    assert_eq!(f32::MIN.to_bits(), 0xff7f_ffff); assert_eq!(f32::MIN_POSITIVE.to_bits(), 0x0080_0000);
    assert_eq!(f32::EPSILON.to_bits(), 0x3400_0000);
    // the core::{f64,f32}::consts specs, read from the model files themselves
    macro_rules! table { ($($c:ident),*) => { vec![$((stringify!($c), std::f64::consts::$c.to_bits(), std::f32::consts::$c.to_bits() as u64)),*] } }
    let real = table!(E, FRAC_1_PI, FRAC_1_SQRT_2, FRAC_2_PI, FRAC_2_SQRT_PI, FRAC_PI_2, FRAC_PI_3, FRAC_PI_4, FRAC_PI_6, FRAC_PI_8, LN_10, LN_2, LOG10_2, LOG10_E, LOG2_10, LOG2_E, PI, SQRT_2, TAU);
    let mut nc = 0;
    for (src, ty) in [(include_str!("../../../python/vopt/crate/ieee64.rs"), "f64"), (include_str!("../../../python/vopt/crate/ieee32.rs"), "f32")] {
        let pre = format!("pub assume_specification[ core::{ty}::consts::");
        for line in src.lines().filter(|l| l.starts_with(&pre)) {
            let name = &line[pre.len()..line.find(" ]").unwrap()];
            let hex = line.rsplit("== 0x").next().unwrap().trim_end_matches(';').trim_end_matches("u64").trim_end_matches("u32").replace('_', "");
            let stated = u64::from_str_radix(&hex, 16).unwrap();
            let r = real.iter().find(|r| r.0 == name).unwrap_or_else(|| panic!("{ty} {name}: not in the table"));
            assert_eq!(stated, if ty == "f64" { r.1 } else { r.2 }, "{ty}::consts::{name}");
            nc += 1;
        }
    }
    assert_eq!(nc, 2 * real.len());
    println!("ok: predicates on {n} f64 + {n} f32 bit patterns, 14 constants, {nc} consts:: specs");
}
