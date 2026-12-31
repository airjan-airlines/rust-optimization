//! Provides functions related to factorial calculations (e.g. binomial
//! coefficient, factorial, multinomial)

use crate::function::gamma;
#[cfg(not(feature = "std"))]
use num_traits::Float as _;
#[allow(unused_imports)]
use crate::vopt_ieee64::*;
#[allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::std_specs::iter::{fold_post, fold_prefix, fold_requires, IteratorSpec};

verus! {

/// The maximum factorial representable
/// by a 64-bit floating point without
/// overflowing
pub const MAX_FACTORIAL: usize = 170;

} // verus!

/// Computes the factorial function `x -> x!` for
/// `170 >= x >= 0`. All factorials larger than `170!`
/// will overflow an `f64`.
///
/// # Remarks
///
/// Returns `f64::INFINITY` if `x > 170`
pub fn factorial(x: u64) -> f64 {
    let x = x as usize;
    FCACHE.get(x).map_or(f64::INFINITY, |&fac| fac)
}

verus! {

/// Computes the logarithmic factorial function `x -> ln(x!)`
/// for `x >= 0`.
///
/// # Remarks
///
/// Returns `0.0` if `x <= 1`
#[verifier::external_body]
pub fn ln_factorial(x: u64) -> (r: f64)
    ensures crate::vopt_ieee64::canon(r) == crate::vopt_ieee64::canon(vopt_box_ln_factorial(x))
{
    let x = x as usize;
    FCACHE
        .get(x)
        .map_or_else(|| gamma::ln_gamma(x as f64 + 1.0), |&fac| fac.ln())
}

} // verus!

/// Computes the binomial coefficient `n choose k`
/// where `k` and `n` are non-negative values.
///
/// # Remarks
///
/// Returns `0.0` if `k > n`
pub fn binomial(n: u64, k: u64) -> f64 {
    if k > n {
        0.0
    } else {
        (0.5 + (ln_factorial(n) - ln_factorial(k) - ln_factorial(n - k)).exp()).floor()
    }
}

/// Computes the natural logarithm of the binomial coefficient
/// `ln(n choose k)` where `k` and `n` are non-negative values
///
/// # Remarks
///
/// Returns `f64::NEG_INFINITY` if `k > n`
pub fn ln_binomial(n: u64, k: u64) -> f64 {
    if k > n {
        f64::NEG_INFINITY
    } else {
        ln_factorial(n) - ln_factorial(k) - ln_factorial(n - k)
    }
}

/// Computes the multinomial coefficient: `n choose n1, n2, n3, ...`
///
/// # Panics
///
/// If the elements in `ni` do not sum to `n`
pub fn multinomial(n: u64, ni: &[u64]) -> f64 {
    checked_multinomial(n, ni).unwrap()
}

verus! {

pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;
pub open spec fn cm_lnf(x: u64) -> f64 { canon(vopt_box_ln_factorial(x)) }
pub open spec fn cm_count(s: Seq<u64>) -> int
    decreases s.len()
{ if s.len() == 0 { 0 } else { cm_count(s.drop_last()) + (s.last() as int) } }
pub open spec fn cm_log_seq(n: u64, s: Seq<u64>) -> f64
    decreases s.len()
{ if s.len() == 0 { cm_lnf(n) } else { fsub(cm_log_seq(n, s.drop_last()), cm_lnf(s.last())) } }
pub open spec fn cm_log_real(n: u64, s: Seq<u64>) -> real
    decreases s.len()
{ if s.len() == 0 { fval(cm_lnf(n)) } else { cm_log_real(n, s.drop_last()) - fval(cm_lnf(s.last())) } }
pub open spec fn cm_abs_sum(n: u64, s: Seq<u64>) -> real
    decreases s.len()
{ if s.len() == 0 { rabs(fval(cm_lnf(n))) } else { cm_abs_sum(n, s.drop_last()) + rabs(fval(cm_lnf(s.last()))) } }

/// `a` is the state of the fold after the items of `s`, starting from `init`.
spec fn cm_state(init: (u64, f64), s: Seq<u64>, a: (u64, f64)) -> bool {
    &&& a.0 as int == init.0 as int + cm_count(s)
    &&& forall|n: u64| same(init.1, #[trigger] cm_lnf(n)) ==> same(a.1, cm_log_seq(n, s))
}

/// `f` is one step of the fold: add the count, subtract its log-factorial.
#[verifier::prophetic]
spec fn cm_step<F: FnMut((u64, f64), &u64) -> (u64, f64)>(f: F) -> bool {
    &&& forall|a: (u64, f64), x: &u64| a.0 + *x <= u64::MAX ==> #[trigger] f.requires((a, x))
    &&& forall|a: (u64, f64), x: &u64, r: (u64, f64)| #[trigger] f.ensures((a, x), r) ==>
        r.0 == a.0 + *x && same(r.1, fsub(a.1, cm_lnf(*x)))
}

proof fn lemma_cm_count_take(s: Seq<u64>, k: int)
    requires 0 <= k <= s.len()
    ensures 0 <= cm_count(s.take(k)) <= cm_count(s)
    decreases s.len()
{
    if k == s.len() {
        assert(s.take(k) =~= s);
        if s.len() > 0 {
            lemma_cm_count_take(s.drop_last(), k - 1);
        }
    } else {
        lemma_cm_count_take(s.drop_last(), k);
        assert(s.drop_last().take(k) =~= s.take(k));
    }
}

proof fn lemma_cm_take_push(s: Seq<u64>, k: int)
    requires 0 <= k < s.len()
    ensures
        s.take(k + 1).drop_last() == s.take(k),
        cm_count(s.take(k + 1)) == cm_count(s.take(k)) + s[k],
        forall|n: u64| #[trigger] cm_log_seq(n, s.take(k + 1)) == fsub(cm_log_seq(n, s.take(k)), cm_lnf(s[k])),
{
    assert(s.take(k + 1).drop_last() =~= s.take(k));
}

proof fn lemma_cm_prefix<F: FnMut((u64, f64), &u64) -> (u64, f64)>(
    items: Seq<&u64>, produces: Seq<bool>, init: (u64, f64), f: F, bs: Seq<(u64, f64)>, j: int,
)
    requires
        fold_prefix(items, produces, init, f, bs),
        cm_step(f),
        0 <= j < bs.len(),
    ensures
        cm_state(init, items.unref().take(j), bs[j]),
    decreases j
{
    let s = items.unref();
    if j > 0 {
        lemma_cm_prefix(items, produces, init, f, bs, j - 1);
        lemma_cm_take_push(s, j - 1);
        assert(f.ensures((bs[j - 1], items[j - 1]), bs[j]));
        assert(*items[j - 1] == s[j - 1]);
    } else {
        assert(s.take(0).len() == 0);
    }
}

broadcast proof fn lemma_cm_fold_requires<F: FnMut((u64, f64), &u64) -> (u64, f64)>(
    items: Seq<&u64>, produces: Seq<bool>, init: (u64, f64), f: F,
)
    requires
        cm_step(f),
        init.0 + cm_count(items.unref()) <= u64::MAX,
    ensures
        #[trigger] fold_requires(items, produces, init, f),
{
    let s = items.unref();
    assert forall|bs: Seq<(u64, f64)>| (#[trigger] fold_prefix(items, produces, init, f, bs)
        && bs.len() - 1 < items.len() && produces[bs.len() - 1])
        implies f.requires((bs.last(), items[bs.len() - 1])) by
    {
        let k = bs.len() - 1;
        lemma_cm_prefix(items, produces, init, f, bs, k);
        lemma_cm_take_push(s, k);
        lemma_cm_count_take(s, k + 1);
        assert(*items[k] == s[k]);
    }
}

broadcast proof fn lemma_cm_fold_post<F: FnMut((u64, f64), &u64) -> (u64, f64)>(
    items: Seq<&u64>, produces: Seq<bool>, init: (u64, f64), f: F, result: (u64, f64),
)
    requires
        #[trigger] fold_post(items, produces, init, f, result),
        cm_step(f),
    ensures
        cm_state(init, items.unref(), result),
{
    let s = items.unref();
    let bs = choose|bs: Seq<(u64, f64)>| #![trigger bs.len()] fold_prefix(items, produces, init, f, bs)
        && bs.len() == items.len() + 1 && result == bs.last();
    lemma_cm_prefix(items, produces, init, f, bs, items.len() as int);
    assert(s.take(items.len() as int) =~= s);
}

/// Computes the multinomial coefficient: `n choose n1, n2, n3, ...`
///
/// Returns `None` if the elements in `ni` do not sum to `n`.
pub fn checked_multinomial(n: u64, ni: &[u64]) -> (r: Option<f64>)
    requires
        cm_count(ni@) <= u64::MAX as int,
    ensures
        exists|v: f64| same(v, ffloor(fadd(0.5f64, fexp(cm_log_seq(n, ni@))))) && r == (if cm_count(ni@) == n as int { Some(v) } else { None }),
{
    broadcast use group_ieee64;
    broadcast use lemma_cm_fold_requires;
    broadcast use lemma_cm_fold_post;
    proof {
        assert(ni@.as_ref().unref() =~= ni@);
        lemma_cm_count_take(ni@, 0);
    }
    let (sum, ret) = if ni.len() < LN_CACHE_MIN_LEN {
        ni.iter().fold((0, ln_factorial(n)), |acc: (u64, f64), &x: &u64| -> (q: (u64, f64))
            requires acc.0 + x <= u64::MAX
            ensures q.0 == acc.0 + x, same(q.1, fsub(acc.1, cm_lnf(x)))
        {
            (acc.0 + x, acc.1 - ln_factorial(x))
        })
    } else {
        sum_and_ln_cached(n, ni)
    };
    proof {
        assert(canon(cm_lnf(n)) == cm_lnf(n));
        assert(same(ret, cm_log_seq(n, ni@)));
        assert(sum as int == cm_count(ni@));
        let w = ffloor(fadd(0.5f64, fexp(cm_log_seq(n, ni@))));
        assert(same(w, w));
        assert forall|v: f64| #[trigger] canon(v) == canon(w) implies same(v, ffloor(fadd(0.5f64, fexp(cm_log_seq(n, ni@))))) by {}
    }

    if sum == n {
        Some((0.5 + ret.exp()).floor())
    } else {
        None
    }
}

/// Number of slots of the log-factorial cache in `sum_and_ln_cached`.
const LN_CACHE_SLOTS: usize = 16;

/// Fewer counts than this are not worth setting up the cache.
const LN_CACHE_MIN_LEN: usize = 8;

/// `ln_factorial` for counts beyond the factorial table. Kept out of line: when
/// inlined into the loop of `sum_and_ln_cached`, a loop constant can end up in
/// a register that `ln_gamma` saves and restores together with the running
/// total, which makes each call wait for the previous one.
#[inline(never)]
fn ln_factorial_large(x: u64) -> (r: f64)
    ensures
        same(r, cm_lnf(x)),
{
    broadcast use group_ieee64;
    ln_factorial(x)
}

/// Returns the sum of `ni` and `ln(n!) - ln(n1!) - ln(n2!) - ...`, subtracted
/// from left to right. Log-factorials go through a small direct-mapped cache,
/// so repeated counts cost a lookup instead of a logarithm.
#[inline(never)]
fn sum_and_ln_cached(n: u64, ni: &[u64]) -> (r: (u64, f64))
    requires
        cm_count(ni@) <= u64::MAX as int,
    ensures
        r.0 as int == cm_count(ni@),
        same(r.1, cm_log_seq(n, ni@)),
{
    broadcast use group_ieee64;
    // A slot is empty while its key belongs to another slot.
    let mut slots = [(0u64, 0.0f64); LN_CACHE_SLOTS];
    slots[0] = (1, 0.0);

    let mut sum: u64 = 0;
    let mut ret = ln_factorial(n);
    for &x in it: ni
        invariant
            it.seq() == ni@.as_ref(),
            cm_count(ni@) <= u64::MAX as int,
            sum as int == cm_count(ni@.take(it.index@ as int)),
            same(ret, cm_log_seq(n, ni@.take(it.index@ as int))),
            forall|j: int| 0 <= j < LN_CACHE_SLOTS && (#[trigger] slots@[j]).0 % 16 == j
                ==> same(slots@[j].1, cm_lnf(slots@[j].0)),
    {
        broadcast use group_ieee64;
        proof {
            let i = it.index@ as int;
            lemma_cm_take_push(ni@, i);
            lemma_cm_count_take(ni@, i + 1);
            assert(x == ni@[i]);
            assert(cm_log_seq(n, ni@.take(i + 1)) == fsub(cm_log_seq(n, ni@.take(i)), cm_lnf(x)));
        }
        sum += x;
        let slot = (x % LN_CACHE_SLOTS as u64) as usize;
        let (key, value) = slots[slot];
        let ln_x = if key == x {
            value
        } else {
            let value = if x > MAX_FACTORIAL as u64 {
                ln_factorial_large(x)
            } else {
                ln_factorial(x)
            };
            slots[slot] = (x, value);
            value
        };
        assert(same(ln_x, cm_lnf(x)));
        ret = ret - ln_x;
    }
    proof { assert(ni@.take(ni@.len() as int) =~= ni@); }
    (sum, ret)
}

} // verus!

// Initialization for pre-computed cache of 171 factorial
// values 0!...170!
const FCACHE: [f64; MAX_FACTORIAL + 1] = {
    let mut fcache = [1.0; MAX_FACTORIAL + 1];

    // `const` only allow while loops
    let mut i = 1;
    while i < MAX_FACTORIAL + 1 {
        fcache[i] = fcache[i - 1] * i as f64;
        i += 1;
    }

    fcache
};

#[rustfmt::skip]
#[cfg(test)]
mod tests {
    use super::*;
    use crate::prec;

    #[test]
    fn test_fcache() {
        assert!((FCACHE[0] - 1.0).abs() < f64::EPSILON);
        assert!((FCACHE[1] - 1.0).abs() < f64::EPSILON);
        assert!((FCACHE[2] - 2.0).abs() < f64::EPSILON);
        assert!((FCACHE[3] - 6.0).abs() < f64::EPSILON);
        assert!((FCACHE[4] - 24.0).abs() < f64::EPSILON);
        assert!((FCACHE[70] - 1197857166996989e85).abs() < f64::EPSILON);
        assert!((FCACHE[170] - 7257415615307994e291).abs() < f64::EPSILON);
    }

    #[test]
    fn test_factorial_and_ln_factorial() {
        let mut fac = 1.0;
        assert_eq!(factorial(0), fac);
        for i in 1..171 {
            fac *= i as f64;
            assert_eq!(factorial(i), fac);
            assert_eq!(ln_factorial(i), fac.ln());
        }
    }

    #[test]
    fn test_factorial_overflow() {
        assert_eq!(factorial(172), f64::INFINITY);
        assert_eq!(factorial(u64::MAX), f64::INFINITY);
    }

    #[test]
    fn test_ln_factorial_does_not_overflow() {
        assert_eq!(ln_factorial(1 << 10), 6078.2118847500501140);
        prec::assert_abs_diff_eq!(
            ln_factorial(1 << 12),
            29978.648060844048236,
            epsilon = 1e-11
        );
        assert_eq!(ln_factorial(1 << 15), 307933.81973375485425);
        assert_eq!(ln_factorial(1 << 17), 1413421.9939462073242);
    }

    #[test]
    fn test_binomial() {
        assert_eq!(binomial(1, 1), 1.0);
        assert_eq!(binomial(5, 2), 10.0);
        assert_eq!(binomial(7, 3), 35.0);
        assert_eq!(binomial(1, 0), 1.0);
        assert_eq!(binomial(0, 1), 0.0);
        assert_eq!(binomial(5, 7), 0.0);
    }

    #[test]
    fn test_ln_binomial() {
        assert_eq!(ln_binomial(1, 1), 1f64.ln());
        prec::assert_abs_diff_eq!(ln_binomial(5, 2), 10f64.ln(), epsilon = 1e-14);
        prec::assert_abs_diff_eq!(ln_binomial(7, 3), 35f64.ln(), epsilon = 1e-14);
        assert_eq!(ln_binomial(1, 0), 1f64.ln());
        assert_eq!(ln_binomial(0, 1), 0f64.ln());
        assert_eq!(ln_binomial(5, 7), 0f64.ln());
    }

    #[test]
    fn test_multinomial() {
        assert_eq!(1.0, multinomial(1, &[1, 0]));
        assert_eq!(10.0, multinomial(5, &[3, 2]));
        assert_eq!(10.0, multinomial(5, &[2, 3]));
        assert_eq!(35.0, multinomial(7, &[3, 4]));
    }

    #[test]
    #[should_panic]
    fn test_multinomial_bad_ni() {
        multinomial(1, &[1, 1]);
    }

    #[test]
    fn test_checked_multinomial_bad_ni() {
        assert!(checked_multinomial(1, &[1, 1]).is_none());
    }
}


// ---- vopt harness (test-only; not part of the optimized code) ----
#[cfg(test)]
#[allow(dead_code, unused_imports, unused_mut, unused_variables, clippy::all)]
mod vopt_harness {
    use super::*;

    /// splitmix64: deterministic, dependency-free.
    pub struct VoptRng(u64);
    impl VoptRng {
        pub fn new(seed: u64) -> Self { VoptRng(seed ^ 0x9E37_79B9_7F4A_7C15) }
        pub fn next_u64(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
        pub fn below(&mut self, n: u64) -> u64 { if n == 0 { 0 } else { self.next_u64() % n } }
        /// Mostly random, often an edge value (0, 1, MAX, powers of two and their neighbours).
        pub fn edgy_u64(&mut self) -> u64 {
            match self.below(8) {
                0 => 0,
                1 => u64::MAX,
                2 => 1,
                3 => 1u64 << self.below(64),
                4 => (1u64 << self.below(64)).wrapping_sub(1),
                _ => self.next_u64(),
            }
        }
        pub fn bytes(&mut self, n: usize) -> Vec<u8> { (0..n).map(|_| self.next_u64() as u8).collect() }
    }

    // vopt:harness:begin
    /// One call of `checked_multinomial(n, &ni)`.
    #[derive(Clone, Debug)]
    pub struct VoptIn { pub n: u64, pub ni: Vec<u64> }
    pub type VoptOut = Option<f64>;

    /// The counts must add up without overflowing (the original panics in debug builds
    /// otherwise). They need not add up to `n`: that is the documented `None` case.
    pub fn vopt_pre(x: &VoptIn) -> bool {
        x.ni.iter().try_fold(0u64, |a, &b| a.checked_add(b)).is_some()
    }

    /// Throws `n` items into `k` equally likely categories.
    fn vopt_throw(rng: &mut VoptRng, n: u64, k: u64) -> VoptIn {
        let mut ni = vec![0u64; k as usize];
        for _ in 0..n { ni[rng.below(k) as usize] += 1; }
        VoptIn { n, ni }
    }

    pub fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn {
        if realistic {
            // The coefficient is only finite for ln(result) < 709, so useful calls with many
            // categories have small counts. Half short, a quarter medium, a quarter long.
            let (k, n) = match rng.below(4) {
                0 | 1 => (2 + rng.below(7), 1 + rng.below(100)),
                2 => (9 + rng.below(24), 10 + rng.below(140)),
                _ => (33 + rng.below(224), 20 + rng.below(150)),
            };
            return vopt_throw(rng, n, k);
        }
        let len = match rng.below(4) {
            0 => rng.below(4),
            1 => rng.below(20),
            2 => 14 + rng.below(6),
            _ => rng.below(300),
        } as usize;
        let kind = rng.below(6);
        let big = rng.next_u64() >> 12;
        let ni: Vec<u64> = (0..len).map(|i| match kind {
            0 => 0,
            1 => rng.below(3),
            2 => i as u64,                       // all distinct
            3 => 165 + rng.below(12),            // around the end of FCACHE
            4 => big + 64 * rng.below(3),        // large, repeated, colliding modulo 2^k
            _ => rng.edgy_u64() >> 10,
        }).collect();
        let sum = ni.iter().fold(0u64, |a, &b| a + b);
        let n = match rng.below(8) { 0 => sum + 1, 1 => sum.saturating_sub(1), 2 => rng.edgy_u64(), _ => sum };
        VoptIn { n, ni }
    }

    pub fn vopt_run(x: &mut VoptIn) -> VoptOut { checked_multinomial(x.n, &x.ni) }
    // vopt:harness:end

    /// Outputs of the region on fixed inputs, one line per case (compared between the original
    /// and the candidate by the orchestrator).
    #[test]
    fn vopt_dump() {
        use std::io::Write;
        let n: usize = std::env::var("VOPT_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(5000);
        let path = std::env::var("VOPT_DUMP").expect("VOPT_DUMP");
        let mut f = std::io::BufWriter::new(std::fs::File::create(&path).unwrap());
        let mut rng = VoptRng::new(0x00C0_FFEE);
        for i in 0..n {
            let x: VoptIn = vopt_gen(&mut rng, i % 2 == 0);
            if !vopt_pre(&x) {
                panic!("VOPT_BAD_INPUT case {i}: vopt_gen produced an input that violates vopt_pre: {:?}", x);
            }
            let mut y = x.clone();
            let out: VoptOut = vopt_run(&mut y);
            let mut line = format!("{:?}", out);
            if line.len() > 4000 { line.truncate(4000); }
            writeln!(f, "case {i} in={:?}", x).unwrap();
            writeln!(f, "case {i} out={line}").unwrap();
        }
        println!("VOPT_DUMP_OK {{\"cases\": {n}}}");
    }

    #[test]
    fn vopt_bench1() {
        let mut rng = VoptRng::new(0x0BE7_C400);
        let n: usize = std::env::var("VOPT_BENCH_N").ok().and_then(|s| s.parse().ok()).unwrap_or(256);
        let rounds: usize = std::env::var("VOPT_BENCH_ROUNDS").ok().and_then(|s| s.parse().ok()).unwrap_or(11);
        let inputs: Vec<VoptIn> = (0..n).map(|_| vopt_gen(&mut rng, true)).collect();
        let mut samples = vec![];
        let mut passes: usize = 1;
        for r in 0..rounds + 2 {
            loop {
                let mut copies: Vec<Vec<VoptIn>> = (0..passes).map(|_| inputs.to_vec()).collect();
                let t = std::time::Instant::now();
                for xs in copies.iter_mut() {
                    for x in xs.iter_mut() {
                        std::hint::black_box(vopt_run(std::hint::black_box(x)));
                    }
                }
                let el = t.elapsed();
                if el.as_micros() < 2000 && passes < (1 << 16) { passes *= 2; continue; }
                if r >= 2 { samples.push(el.as_nanos() as f64 / (passes * inputs.len().max(1)) as f64); }
                break;
            }
        }
        samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
        println!("VOPT_BENCH1 {{\"ns\": {:.4}, \"min\": {:.4}, \"n\": {n}, \"rounds\": {rounds}}}", samples[samples.len() / 2], samples[0]);
    }
}
