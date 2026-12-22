// Iterator::sum on floats: left to right from -0.0 (Rust's own definition).
#[path = "ieee64.rs"] pub mod vopt_ieee64;
#[path = "ieee32.rs"] pub mod vopt_ieee32;
use vopt_ieee32::*;
use vstd::prelude::*;
use vopt_ieee64::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
verus! {
broadcast use group_ieee64, group_ieee32;

// by reference: `xs.iter().sum::<f64>()`
pub fn sum_ref(xs: &[f64]) -> (s: f64) ensures same(s, fsum_seq(xs@)) {
    let s = xs.iter().sum::<f64>();
    assert(xs@.as_ref().unref() =~= xs@);
    s
}

// mapped (candle's RMSNorm): the closure gets an ensures; erased, it is the original code
pub fn sum_sq(src: &[f32]) -> (s: f32) ensures same32(s, fsum_seq32(src@.map_values(|v: f32| fmul32(v, v)))) {
    let m = src.iter().map(|&v: &f32| -> (r: f32) ensures same32(r, fmul32(v, v)) { v * v });
    let ghost rem = IteratorSpec::remaining(&m);
    let s = m.sum::<f32>();
    let ghost want = src@.map_values(|v: f32| fmul32(v, v));
    assert(same_seq32(rem, want)) by {
        assert forall|k: int| 0 <= k < rem.len() implies #[trigger] same32(rem[k], want[k]) by {
            assert(IteratorSpec::produces(&m)[k]);
        }
    }
    proof { lemma_fsum_same32(rem, want); }
    s
}

// the empty sum is -0.0, not 0.0
pub fn empty() -> (s: f64) ensures same(s, fneg(0.0f64)) {
    let v: [f64; 0] = [];
    let s = v.iter().sum::<f64>();
    proof { lemma_fsum_empty(); }
    assert(v@ =~= Seq::<f64>::empty());
    assert(v@.as_ref().unref() =~= Seq::<f64>::empty());
    s
}

// two items: ((-0.0 + a) + b)
pub fn two(a: f64, b: f64) -> (s: f64) ensures same(s, fadd(a, b)) {
    let v = [a, b];
    let s = v.iter().sum::<f64>();
    let ghost q = v@.as_ref().unref();
    assert(q =~= seq![a, b]);
    proof {
        lemma_fsum_empty(); lemma_fsum_push(Seq::empty(), a); lemma_fsum_push(seq![a], b);
        assert(Seq::<f64>::empty().push(a) =~= seq![a]); assert(seq![a].push(b) =~= seq![a, b]);
        lemma_add_neg_zero(a); lemma_add_comm(fneg(0.0f64), a);
        assert(fadd(fadd(fneg(0.0f64), a), b) == fadd(canon(a), b));
        assert(canon(canon(a)) == canon(a));
    }
    s
}
}
