// f32: the generated model (ieee32.rs) proves the same kinds of facts as for f64.
use vstd::prelude::*;
#[path = "ieee64.rs"]
pub mod vopt_ieee64;
#[path = "ieee32.rs"]
pub mod vopt_ieee32;
use vopt_ieee32::*;
verus! {
broadcast use group_ieee32, group_ieee32_casts;

// ---------------------------------------------------------------- bit-exact
/// original: no proof needed
pub fn mid(a: f32, b: f32) -> (r: f32)
    ensures same32(r, fdiv32(fadd32(a, b), 2.0f32)),
{
    (a + b) / 2.0
}

/// candidate: x / 2.0 -> x * 0.5, for ALL inputs
pub fn mid_fast(a: f32, b: f32) -> (r: f32)
    ensures same32(r, fdiv32(fadd32(a, b), 2.0f32)),
{
    proof { lemma_mul_half32(fadd32(a, b)); }
    (a + b) * 0.5
}

/// x + x -> x * 2.0, for ALL inputs
pub fn twice(x: f32) -> (r: f32)
    ensures same32(r, fadd32(x, x)),
{
    proof { lemma_mul_two32(x); }
    x * 2.0
}

/// f32 -> f64 -> f32 gives back the same float (NaN: some NaN), for ALL inputs
pub fn round_trip(x: f32) -> (r: f32)
    ensures same32(r, x),
{
    let w = x as f64;
    let r = w as f32;
    proof {
        if isinf32(x) {
            lemma_inf_unique32(r, x);
        } else if !isnan32(x) {
            lemma_fin_bound32(x);
            lemma_consts32();
            lemma_rnd_exact32(x, fval32(x));
            lemma_val_eq32(r, x);
        }
    }
    r
}

// ---------------------------------------------------------------- error bound
pub open spec fn ok3(a: f32, b: f32, c: f32) -> bool {
    fin32(a) && fin32(b) && fin32(c) && rabs32(fval32(a)) <= MAXF32() / (8 as real)
        && rabs32(fval32(b)) <= MAXF32() / (8 as real) && rabs32(fval32(c)) <= MAXF32() / (8 as real)
}

pub open spec fn sum_abs3(a: f32, b: f32, c: f32) -> real { rabs32(fval32(a)) + rabs32(fval32(b)) + rabs32(fval32(c)) }

/// two chained rounded additions: error <= 2u(|x|+|y|+|z|)
proof fn chain2(x: real, y: real, z: real, s: real, r: real, ut: real, u: real)
    requires
        (0 as real) < ut, ut <= u, ut == u / ((1 as real) + u), (0 as real) < u, u <= (1 as real) / (1024 as real),
        rabs32(s - (x + y)) <= ut * rabs32(x + y),
        rabs32(r - (s + z)) <= ut * rabs32(s + z),
    ensures rabs32(r - (x + y + z)) <= (2 as real) * u * (rabs32(x) + rabs32(y) + rabs32(z)),
{
    let a = rabs32(x) + rabs32(y) + rabs32(z);
    assert(rabs32(s + z) <= rabs32(s - (x + y)) + rabs32(x + y) + rabs32(z));
    assert(ut * ((2 as real) + ut) <= (2 as real) * u) by (nonlinear_arith) requires ut == u / ((1 as real) + u), (0 as real) < u;
    assert(rabs32(r - (x + y + z)) <= ut * rabs32(x + y) + ut * (ut * rabs32(x + y) + rabs32(x + y) + rabs32(z))) by (nonlinear_arith)
        requires rabs32(s - (x + y)) <= ut * rabs32(x + y), rabs32(r - (s + z)) <= ut * rabs32(s + z),
            rabs32(s + z) <= rabs32(s - (x + y)) + rabs32(x + y) + rabs32(z), (0 as real) < ut;
    assert(ut * rabs32(x + y) + ut * (ut * rabs32(x + y) + rabs32(x + y) + rabs32(z)) <= (2 as real) * u * a) by (nonlinear_arith)
        requires rabs32(x + y) <= rabs32(x) + rabs32(y), a == rabs32(x) + rabs32(y) + rabs32(z), ut * ((2 as real) + ut) <= (2 as real) * u,
            (0 as real) < ut, ut <= u, (0 as real) <= rabs32(z);
}

/// (x + y) + z is within 2u * sum|.| of the exact sum
proof fn sum_then(x: f32, y: f32, z: f32)
    requires ok3(x, y, z),
    ensures fin32(fadd32(fadd32(x, y), z)),
        rabs32(fval32(fadd32(fadd32(x, y), z)) - (fval32(x) + fval32(y) + fval32(z))) <= (2 as real) * U32() * sum_abs3(x, y, z),
{
    lemma_consts32();
    let m = MAXF32();
    assert(rabs32(fval32(x) + fval32(y)) <= m / (4 as real)) by (nonlinear_arith)
        requires rabs32(fval32(x)) <= m / (8 as real), rabs32(fval32(y)) <= m / (8 as real), m > (0 as real);
    lemma_fadd_val32(x, y);
    let s = fadd32(x, y);
    lemma_rnd_err_add32(x, y);
    let (u, xs, v) = (U32(), fval32(x) + fval32(y), fval32(s));
    assert(rabs32(v + fval32(z)) <= m) by (nonlinear_arith)
        requires rabs32(v - xs) <= u * rabs32(xs), rabs32(xs) <= m / (4 as real), rabs32(fval32(z)) <= m / (8 as real),
            (0 as real) < u, u <= (1 as real) / (1024 as real), m > (0 as real);
    lemma_fadd_val32(s, z);
    lemma_rnd_err_add32(s, z);
    chain2(fval32(x), fval32(y), fval32(z), fval32(s), fval32(fadd32(s, z)), UT32(), U32());
}

/// x + (y + z): the same bound (rotate the arguments)
proof fn sum_first(x: f32, y: f32, z: f32)
    requires ok3(x, y, z),
    ensures fin32(fadd32(x, fadd32(y, z))),
        rabs32(fval32(fadd32(x, fadd32(y, z))) - (fval32(x) + fval32(y) + fval32(z))) <= (2 as real) * U32() * sum_abs3(x, y, z),
{
    lemma_consts32();
    let m = MAXF32();
    assert(rabs32(fval32(y) + fval32(z)) <= m / (4 as real)) by (nonlinear_arith)
        requires rabs32(fval32(y)) <= m / (8 as real), rabs32(fval32(z)) <= m / (8 as real), m > (0 as real);
    lemma_fadd_val32(y, z);
    let s = fadd32(y, z);
    lemma_rnd_err_add32(y, z);
    let (u, ys, v) = (U32(), fval32(y) + fval32(z), fval32(s));
    assert(rabs32(fval32(x) + v) <= m) by (nonlinear_arith)
        requires rabs32(v - ys) <= u * rabs32(ys), rabs32(ys) <= m / (4 as real), rabs32(fval32(x)) <= m / (8 as real),
            (0 as real) < u, u <= (1 as real) / (1024 as real), m > (0 as real);
    lemma_fadd_val32(x, s);
    lemma_rnd_err_add32(x, s);
    chain2(fval32(y), fval32(z), fval32(x), fval32(s), fval32(fadd32(x, s)), UT32(), U32());
}

/// original and candidate of a reassociation: both within the same bound of the exact sum
pub fn sum3(a: f32, b: f32, c: f32) -> (r: f32)
    requires ok3(a, b, c),
    ensures fin32(r), rabs32(fval32(r) - (fval32(a) + fval32(b) + fval32(c))) <= (2 as real) * U32() * sum_abs3(a, b, c),
{
    proof { sum_then(a, b, c); lemma_canon_eq_fin32(fadd32(fadd32(a, b), c), fadd32(fadd32(a, b), c)); }
    (a + b) + c
}

pub fn sum3_fast(a: f32, b: f32, c: f32) -> (r: f32)
    requires ok3(a, b, c),
    ensures fin32(r), rabs32(fval32(r) - (fval32(a) + fval32(b) + fval32(c))) <= (2 as real) * U32() * sum_abs3(a, b, c),
{
    proof { sum_first(a, b, c); }
    a + (b + c)
}

} // verus!
