use vstd::prelude::*;
#[path = "ieee64.rs"]
mod ieee64;
use ieee64::*;
verus! {
broadcast use group_ieee64;

/// the exact float for an integer n (bit-exact contract: value and sign of zero)
pub open spec fn is_int_float(r: f64, n: int) -> bool { fin(r) && fval(r) == (n as real) && (n == 0 ==> !neg(r)) }

proof fn int_exact(n: int, o: f64)
    requires res_from_int(n, o), -0x20_0000_0000_0000 <= n <= 0x20_0000_0000_0000,
    ensures is_int_float(o, n),
{ lemma_rnd_int(n); }

/// original: convert both, add as floats
pub fn sum_conv(a: i32, b: i32) -> (r: f64)
    ensures is_int_float(r, a as int + b as int),
{
    let x = a as f64;
    let y = b as f64;
    proof { int_exact(a as int, x); int_exact(b as int, y); lemma_consts(); lemma_rnd_int(a as int + b as int); }
    let r = x + y;
    proof { lemma_add(x, y, r); lemma_fval_sign(x); lemma_fval_sign(y); }
    r
}

/// candidate: add as integers, convert once (bit-identical result)
pub fn sum_int(a: i32, b: i32) -> (r: f64)
    ensures is_int_float(r, a as int + b as int),
{
    let s = a as i64 + b as i64;
    let r = s as f64;
    proof { int_exact(s as int, r); }
    r
}

} // verus!
