//! Provides the [Mann-Whitney U test](https://en.wikipedia.org/wiki/Mann–Whitney_U_test#) and related
//! functions

use num_traits::clamp;
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::vopt_ieee64::*;

use crate::distribution::{ContinuousCDF, Normal};
use crate::stats_tests::Alternative;

/// Represents the errors that can occur when computing the mannwhitneyu function
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[non_exhaustive]
pub enum MannWhitneyUError {
    /// at least one element of the input data can not be compared to another element (possibly due
    /// to float NaNs)
    UncomparableData,
    /// the samples for both `x` and `y` must be at least length 1
    SampleTooSmall,
    /// `MannWhitneyUMethod::Exact` is not implemented for data where ties exist
    ExactMethodWithTiesInData,
}

impl core::fmt::Display for MannWhitneyUError {
    #[cfg_attr(coverage_nightly, coverage(off))]
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        match self {
            MannWhitneyUError::UncomparableData => {
                write!(f, "elements in the data are not comparable")
            }
            MannWhitneyUError::SampleTooSmall => write!(
                f,
                "the samples for both `x` and `y` must be at least length 1"
            ),
            MannWhitneyUError::ExactMethodWithTiesInData => write!(
                f,
                "using the Exact method with ties in input data is not supported"
            ),
        }
    }
}

impl core::error::Error for MannWhitneyUError {}

/// Represents the different methods that can be used when calculating the p-value for the
/// mannwhitneyu function
pub enum MannWhitneyUMethod {
    /// determine method based on input data provided in `x` and `y`. Will use `Exact` for smaller
    /// sample sizes and `AsymptoticInclContinuityCorrection` for larger samples and when there
    /// are ties in the data
    Automatic,
    /// calculate the exact p-value
    Exact,
    /// calculate an approximated (via normal distribution) p-value including a continuity
    /// correction
    AsymptoticInclContinuityCorrection,
    /// calculate an approximated (via normal distribution) p-value excluding a continuity
    /// correction
    AsymptoticExclContinuityCorrection,
}

/// ranks data and accounts for ties to calculate the U statistic
fn rankdata_mwu<T: PartialOrd>(mut y: Vec<T>) -> Result<(Vec<f64>, Vec<usize>), MannWhitneyUError> {
    let mut j = (0..y.len()).collect::<Vec<usize>>();

    // check to make sure data can be compared to generate the ranks
    for i in 0..y.len() {
        for k in i + 1..y.len() {
            if y[i].partial_cmp(&y[k]).is_none() {
                return Err(MannWhitneyUError::UncomparableData);
            }
        }
    }

    // calculate the ordinal rank minus 1 (ordinal index) in j which is roughly equivalent to
    // np.argsort. Additionally sort xy at the same time
    let mut zipped: Vec<_> = j.into_iter().zip(y).collect();
    zipped.sort_by(|(_, a), (_, b)| {
        a.partial_cmp(b)
            .expect("NaN should not exist or be filtered out by this point")
    });
    (j, y) = zipped.into_iter().unzip();

    let mut ranks_sorted: Vec<f64> = vec![999.0; y.len()];
    let mut t: Vec<usize> = vec![999; y.len()];

    let mut k = 0;
    let mut count = 1;
    let n = y.len();

    for i in 1..n {
        if y[i] != y[i - 1] {
            let ordinal_rank = k + 1;
            let rank = ordinal_rank as f64 + (count as f64 - 1.0) / 2.0;
            // repeat the rank in the event of ties
            ranks_sorted[k..i].fill(rank);
            // for ties, match scipy logic and have first occurrence be the count
            // and all additional occurrences be 0
            t[k] = count;
            t[(k + 1)..i].fill(0);

            // reset to handle next occurrence of a unique value
            k = i;
            count = 0;
        }
        count += 1;
    }

    // handle from the last set of unique values to the end
    // same logic as above except goes until n (instead of i) including the last count increment
    let ordinal_rank = k + 1;
    let rank = ordinal_rank as f64 + (count as f64 - 1.0) / 2.0;
    ranks_sorted[k..n].fill(rank);
    t[k] = count;
    t[(k + 1)..n].fill(0);

    // leverage the ordinal indices from j to reverse into to the original ordering
    let mut ranks = ranks_sorted;
    let mut zipped: Vec<_> = j.into_iter().zip(ranks).collect();
    zipped.sort_by(|(i, _), (j, _)| i.partial_cmp(j).unwrap());
    (_, ranks) = zipped.into_iter().unzip::<usize, f64, Vec<_>, Vec<_>>();

    Ok((ranks, t))
}

/// based on https://github.com/scipy/scipy/blob/92d2a8592782ee19a1161d0bf3fc2241ba78bb63/scipy/stats/_mannwhitneyu.py#L149
fn calc_mwu_asymptotic_pvalue(
    u: f64,
    n1: usize,
    n2: usize,
    t: Vec<usize>,
    continuity: bool,
) -> f64 {
    let mu = ((n1 * n2) as f64) / 2.0;

    let tie_term = t.iter().map(|x| x.pow(3) - x).sum::<usize>();

    let n1 = n1 as f64;
    let n2 = n2 as f64;
    let n = n1 + n2;

    let s: f64 = (n1 * n2 / 12.0 * ((n + 1.0) - tie_term as f64 / (n * (n - 1.0)))).sqrt();

    let mut numerator = u - mu;
    if continuity {
        numerator -= 0.5;
    }

    let z = numerator / s;

    // NOTE: z could be infinity (if all input values are the same for example)
    // but the Normal CDF should handle this in a consistent way with scipy
    let norm_dist = Normal::default();
    1.0 - norm_dist.cdf(z)
}

verus! {

broadcast use group_ieee64;

/// The size of the smaller sample.
pub open spec fn mwu_k(n1: int, n2: int) -> int { if n1 <= n2 { n1 } else { n2 } }

/// Number of ways to choose k of m items (Pascal's rule).
pub open spec fn mwu_binom(m: nat, k: nat) -> nat
    decreases m
{
    if k == 0 { 1 }
    else if m == 0 { 0 }
    else { mwu_binom((m - 1) as nat, (k - 1) as nat) + mwu_binom((m - 1) as nat, k) }
}

/// Number of ways to choose k distinct indices from lo..n such that
/// u <= (base + sum of the chosen indices) as f64. Each step either takes index lo or skips it.
pub open spec fn mwu_hits(u: f64, lo: int, n: int, k: nat, base: int) -> nat
    decreases n - lo
{
    if k == 0 { if cmp_le(u, ffrom_int(base)) { 1 } else { 0 } }
    else if lo >= n { 0 }
    else { mwu_hits(u, lo + 1, n, (k - 1) as nat, base + lo) + mwu_hits(u, lo + 1, n, k, base) }
}

/// Among all assignments of ranks 1..=n1+n2 to the smaller sample (size k), the number whose
/// U statistic, (sum of 0-based indices) + k - k(k+1)/2, is at least u.
pub open spec fn mwu_count(u: f64, n1: int, n2: int) -> nat {
    let k = mwu_k(n1, n2);
    mwu_hits(u, 0, n1 + n2, k as nat, k - (k * (k + 1)) / 2)
}

/// The number of such assignments.
pub open spec fn mwu_total(n1: int, n2: int) -> nat {
    mwu_binom((n1 + n2) as nat, mwu_k(n1, n2) as nat)
}

/// The p-value as the original computes it: hits / total, complemented when x is the smaller
/// (or equally large) sample.
pub open spec fn mwu_pvalue(u: f64, n1: int, n2: int) -> f64 {
    let frac = fdiv(ffrom_int(mwu_count(u, n1, n2) as int), ffrom_int(mwu_total(n1, n2) as int));
    if n1 <= n2 { fsub(1.0f64, frac) } else { frac }
}

proof fn lemma_binom_zero(m: nat, k: nat)
    requires m < k,
    ensures mwu_binom(m, k) == 0,
    decreases m,
{
    if m > 0 { lemma_binom_zero((m - 1) as nat, (k - 1) as nat); lemma_binom_zero((m - 1) as nat, k); }
}

proof fn lemma_hits_zero(u: f64, lo: int, n: int, k: nat, base: int)
    requires n - lo < k, k >= 1,
    ensures mwu_hits(u, lo, n, k, base) == 0,
    decreases n - lo,
{
    if lo < n {
        lemma_hits_zero(u, lo + 1, n, (k - 1) as nat, base + lo);
        lemma_hits_zero(u, lo + 1, n, k, base);
    }
}

/// C(k + m, k) >= k * m + 1: the number of distinct U values.
proof fn lemma_binom_lower(k: nat, m: nat)
    requires k >= 1,
    ensures mwu_binom(k + m, k) >= k * m + 1,
    decreases k + m,
{
    assert(mwu_binom(k + m, k) == mwu_binom((k + m - 1) as nat, (k - 1) as nat) + mwu_binom((k + m - 1) as nat, k));
    if m == 0 {
        if k > 1 { lemma_binom_lower((k - 1) as nat, 0); }
        assert(k * m == 0) by (nonlinear_arith) requires m == 0;
        assert((k - 1) * m == 0) by (nonlinear_arith) requires m == 0;
    } else {
        lemma_binom_lower(k, (m - 1) as nat);
        assert((k + (m - 1) as nat) as nat == (k + m - 1) as nat);
        assert(k * (m - 1) + 1 >= m) by (nonlinear_arith) requires k >= 1, m >= 1;
        if k > 1 {
            lemma_binom_lower((k - 1) as nat, m);
            assert(((k - 1) as nat + m) as nat == (k + m - 1) as nat);
            assert((k - 1) * m + m == k * m) by (nonlinear_arith);
        } else {
            assert(k * m == m) by (nonlinear_arith) requires k == 1;
        }
    }
}

/// Number of ways to choose k of k + m ranks with a U value of s: the coefficient of q^s in the
/// Gaussian binomial (k + m choose k)_q. Splits on whether the smallest rank is chosen.
spec fn mwu_ucount(k: int, m: int, s: int) -> nat
    decreases k + m
{
    if k < 0 || m < 0 || s < 0 { 0 }
    else if k == 0 || m == 0 { if s == 0 { 1 } else { 0 } }
    else { mwu_ucount(k - 1, m, s) + mwu_ucount(k, m - 1, s - k) }
}

/// Number of ways with a U value less than t.
spec fn mwu_below(k: int, m: int, t: int) -> nat
    decreases t
{
    if t <= 0 { 0 } else { mwu_below(k, m, t - 1) + mwu_ucount(k, m, t - 1) }
}

/// The same recursion, splitting on whether the largest rank is chosen.
proof fn lemma_ucount_largest(k: int, m: int, s: int)
    requires k >= 1, m >= 1,
    ensures mwu_ucount(k, m, s) == mwu_ucount(k - 1, m, s - m) + mwu_ucount(k, m - 1, s),
    decreases k + m,
{
    reveal_with_fuel(mwu_ucount, 3);
    if s >= 0 {
        if k > 1 { lemma_ucount_largest(k - 1, m, s); }
        if m > 1 { lemma_ucount_largest(k, m - 1, s - k); }
        assert(s - k - (m - 1) == s - m - (k - 1));
    }
}

/// (1 - q^k) (k + m choose k)_q == (1 - q^(k + m)) (k + m - 1 choose k - 1)_q
proof fn lemma_ucount_step(k: int, m: int, s: int)
    requires k >= 1, m >= 1,
    ensures mwu_ucount(k, m, s) + mwu_ucount(k - 1, m, s - (m + k)) == mwu_ucount(k - 1, m, s) + mwu_ucount(k, m, s - k),
{
    lemma_ucount_largest(k, m, s - k);
    assert(s - k - m == s - (m + k));
}

/// A single rank reaches each U value in 0..=m once.
proof fn lemma_ucount_one(m: int, s: int)
    requires m >= 0,
    ensures mwu_ucount(1, m, s) == if 0 <= s <= m { 1nat } else { 0nat },
    decreases m,
{
    reveal_with_fuel(mwu_ucount, 2);
    if m > 0 { lemma_ucount_one(m - 1, s - 1); }
}

proof fn lemma_below_base(k: int, m: int, t: int)
    requires k >= 0, m >= 0, k == 0 || m == 0,
    ensures mwu_below(k, m, t) == if t > 0 { 1nat } else { 0nat },
    decreases t,
{
    if t > 0 { lemma_below_base(k, m, t - 1); }
}

proof fn lemma_below_rec(k: int, m: int, t: int)
    requires k >= 1, m >= 1,
    ensures
        mwu_below(k, m, t) == mwu_below(k - 1, m, t) + mwu_below(k, m - 1, t - k),
        mwu_below(k, m, t) == mwu_below(k - 1, m, t - m) + mwu_below(k, m - 1, t),
    decreases t,
{
    if t > 0 {
        lemma_below_rec(k, m, t - 1);
        lemma_ucount_largest(k, m, t - 1);
        assert(t - 1 - k == t - k - 1 && t - 1 - m == t - m - 1);
    }
}

proof fn lemma_binom_full(k: nat)
    ensures mwu_binom(k, k) == 1,
    decreases k,
{
    if k > 0 { lemma_binom_full((k - 1) as nat); lemma_binom_zero((k - 1) as nat, k); }
}

/// U is distributed symmetrically over 0..=k * m.
proof fn lemma_below_symmetric(k: int, m: int, t: int)
    requires k >= 0, m >= 0,
    ensures mwu_below(k, m, t) + mwu_below(k, m, k * m + 1 - t) == mwu_binom((k + m) as nat, k as nat),
    decreases k + m,
{
    if k == 0 || m == 0 {
        assert(k * m == 0) by (nonlinear_arith) requires k == 0 || m == 0;
        lemma_below_base(k, m, t);
        lemma_below_base(k, m, 1 - t);
        if k > 0 { lemma_binom_full(k as nat); }
    } else {
        let w = k * m + 1 - t;
        assert((k - 1) * m + 1 - t == w - m) by (nonlinear_arith) requires w == k * m + 1 - t;
        assert(k * (m - 1) + 1 - (t - k) == w) by (nonlinear_arith) requires w == k * m + 1 - t;
        lemma_below_symmetric(k - 1, m, t);
        lemma_below_symmetric(k, m - 1, t - k);
        lemma_below_rec(k, m, t);
        lemma_below_rec(k, m, w);
    }
}

proof fn lemma_count_bounds(k: int, m: int, s: int)
    requires k >= 0, m >= 0,
    ensures
        mwu_below(k, m, s) <= mwu_binom((k + m) as nat, k as nat),
        mwu_ucount(k, m, s) <= mwu_binom((k + m) as nat, k as nat),
{
    lemma_below_symmetric(k, m, s);
    lemma_below_symmetric(k, m, s + 1);
}

/// The enumeration of `mwu_hits` counts the ways with a U value of at least t. `off` is the U
/// value of the combination that takes the next k indices.
proof fn lemma_hits_below(u: f64, lo: int, n: int, k: int, base: int, off: int, t: int, max: int)
    requires
        k >= 0, n - lo - k >= 0,
        2 * off == 2 * base + 2 * (lo * k) + k * (k - 1),
        0 <= off, off + k * (n - lo - k) <= max,
        forall|j: int| 0 <= j <= max ==> (#[trigger] cmp_le(u, ffrom_int(j)) <==> j >= t),
    ensures
        mwu_hits(u, lo, n, k as nat, base) + mwu_below(k, n - lo - k, t - off) == mwu_binom((n - lo) as nat, k as nat),
    decreases n - lo,
{
    let m = n - lo - k;
    if k == 0 {
        assert(lo * k == 0 && k * (k - 1) == 0 && k * m == 0) by (nonlinear_arith) requires k == 0;
        lemma_below_base(0, m, t - off);
        assert(cmp_le(u, ffrom_int(base)) <==> base >= t);
    } else {
        assert(2 * ((lo + 1) * (k - 1)) + (k - 1) * (k - 2) + 2 * lo == 2 * (lo * k) + k * (k - 1)) by (nonlinear_arith);
        assert((k - 1) * m <= k * m) by (nonlinear_arith) requires m >= 0;
        assert(n - (lo + 1) - (k - 1) == m);
        lemma_hits_below(u, lo + 1, n, k - 1, base + lo, off, t, max);
        assert((n - lo - 1) as nat == (n - (lo + 1)) as nat);
        if m == 0 {
            lemma_hits_zero(u, lo + 1, n, k as nat, base);
            lemma_binom_zero((n - lo - 1) as nat, k as nat);
            lemma_below_base(k, 0, t - off);
            lemma_below_base(k - 1, 0, t - off);
        } else {
            assert((lo + 1) * k == lo * k + k) by (nonlinear_arith);
            assert(off + k + k * (m - 1) == off + k * m) by (nonlinear_arith);
            assert(n - (lo + 1) - k == m - 1);
            lemma_hits_below(u, lo + 1, n, k, base, off + k, t, max);
            lemma_below_rec(k, m, t - off);
            assert(t - off - k == t - (off + k));
        }
    }
}

/// k * C(n, k) == n * C(n - 1, k - 1)
proof fn lemma_binom_absorb(n: nat, k: nat)
    requires n >= 1, k >= 1,
    ensures k * mwu_binom(n, k) == n * mwu_binom((n - 1) as nat, (k - 1) as nat),
    decreases n,
{
    let p = (n - 1) as nat;
    let x = mwu_binom(p, (k - 1) as nat);
    let y = mwu_binom(p, k);
    assert(mwu_binom(n, k) == x + y);
    if n == 1 {
        assert(y == 0);
        assert(k * (x + y) == n * x) by (nonlinear_arith) requires n == 1, y == 0, k == 1 || x == 0;
    } else {
        lemma_binom_absorb(p, k);
        let z = mwu_binom((p - 1) as nat, (k - 1) as nat);
        assert(k * y == p * z);
        if k == 1 {
            assert(x == 1 && z == 1);
            assert(k * (x + y) == n * x) by (nonlinear_arith) requires k == 1, x == 1, z == 1, k * y == p * z, p == n - 1;
        } else {
            lemma_binom_absorb(p, (k - 1) as nat);
            let w = mwu_binom((p - 1) as nat, (k - 2) as nat);
            assert(((k - 1) as nat - 1) as nat == (k - 2) as nat);
            assert(x == w + z);
            assert((k - 1) * x == p * w);
            assert(k * (x + y) == n * x) by (nonlinear_arith)
                requires k * y == p * z, (k - 1) * x == p * w, x == w + z, p == n - 1;
        }
    }
}

/// C(m + i, i) grows with i.
proof fn lemma_binom_grows(m: nat, i: nat, k: nat)
    requires i <= k,
    ensures mwu_binom(m + i, i) <= mwu_binom(m + k, k),
    decreases k - i,
{
    if i < k {
        lemma_binom_grows(m, i + 1, k);
        assert((m + (i + 1) - 1) as nat == m + i);
        assert(mwu_binom(m + (i + 1), i + 1) == mwu_binom(m + i, i) + mwu_binom(m + i, i + 1));
    }
}

/// A whole number up to 2^53 converts exactly.
proof fn lemma_from_int_exact(n: int)
    requires 0 <= n <= 0x20_0000_0000_0000,
    ensures fin(ffrom_int(n)), fval(ffrom_int(n)) == (n as real),
{
    lemma_rnd_int(n);
    let g = if n == 0 { lemma_some_zero(false) } else { ax_int_repr(n) };
    assert(res_from_int(n, g));
    assert(res_from_int(n, ffrom_int(n)));
}

proof fn lemma_le_mono(u: f64, a: int, b: int)
    requires 0 <= a <= b <= 0x20_0000_0000_0000, cmp_le(u, ffrom_int(a)),
    ensures cmp_le(u, ffrom_int(b)),
{
    lemma_from_int_exact(a);
    lemma_from_int_exact(b);
}

/// smallest whole number `t <= max` with `u <= t`, or `max + 1` if there is none
fn mwu_threshold(u: f64, max: usize) -> (t: usize)
    requires
        max < 0x7fff_ffff,
    ensures
        t <= max + 1,
        forall|j: int| 0 <= j <= max ==> (#[trigger] cmp_le(u, ffrom_int(j)) <==> j >= t),
{
    // without ties U is a whole number, so it normally is its own threshold
    let guess = u as usize;
    if guess <= max && u <= guess as f64 && (guess == 0 || u > (guess - 1) as f64) {
        proof {
            assert forall|j: int| 0 <= j <= max implies (#[trigger] cmp_le(u, ffrom_int(j)) <==> j >= guess) by {
                if j >= guess {
                    lemma_le_mono(u, guess as int, j);
                } else if cmp_le(u, ffrom_int(j)) {
                    lemma_le_mono(u, j, guess - 1);
                }
            }
        }
        return guess;
    }

    let mut lo = 0;
    let mut hi = max + 1;
    while lo < hi
        invariant
            lo <= hi <= max + 1, max < 0x7fff_ffff,
            forall|j: int| 0 <= j < lo ==> !#[trigger] cmp_le(u, ffrom_int(j)),
            forall|j: int| hi <= j <= max ==> #[trigger] cmp_le(u, ffrom_int(j)),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if u <= mid as f64 {
            proof {
                assert forall|j: int| mid <= j <= max implies #[trigger] cmp_le(u, ffrom_int(j)) by {
                    lemma_le_mono(u, mid as int, j);
                }
            }
            hi = mid;
        } else {
            proof {
                assert forall|j: int| 0 <= j < mid + 1 implies !#[trigger] cmp_le(u, ffrom_int(j)) by {
                    if cmp_le(u, ffrom_int(j)) { lemma_le_mono(u, j, mid as int); }
                }
            }
            lo = mid + 1;
        }
    }
    lo
}

/// `(m + k) choose k`, or `None` if an intermediate product does not fit
fn mwu_combinations(k: usize, m: usize) -> (r: Option<i64>)
    requires
        m + k < usize::MAX, m + k <= i64::MAX,
    ensures
        r matches Some(t) ==> t == mwu_binom((m + k) as nat, k as nat),
        r is None ==> k * mwu_binom((m + k) as nat, k as nat) > i64::MAX,
{
    let mut total: i64 = 1;
    for i in 1..k + 1
        invariant
            m + k < usize::MAX, m + k <= i64::MAX,
            total == mwu_binom((m + i - 1) as nat, (i - 1) as nat),
    {
        proof {
            let b = mwu_binom((m + i) as nat, i as nat);
            lemma_binom_absorb((m + i) as nat, i as nat);
            assert(total * (m + i) == i * b) by (nonlinear_arith) requires i * b == (m + i) * total;
            lemma_binom_grows(m as nat, i as nat, k as nat);
            let c = mwu_binom((m + k) as nat, k as nat);
            assert(i * b <= k * c) by (nonlinear_arith) requires 0 <= i <= k, 0 <= b <= c;
            assert((i * b) / (i as int) == b) by (nonlinear_arith) requires i >= 1;
            assert(i * b >= 0) by (nonlinear_arith) requires i >= 1, b >= 0;
        }
        // exact division: this is `(m + i) choose i`
        total = total.checked_mul((m + i) as i64)? / i as i64;
    }
    Some(total)
}

proof fn lemma_sum_below(v: Seq<i64>, k: int, m: int, j: int)
    requires
        0 <= j <= v.len(),
        forall|x: int| 0 <= x < v.len() ==> #[trigger] v[x] == mwu_ucount(k, m, x),
    ensures
        v.take(j).fold_left(0int, |sum: int, value: i64| sum + value) == mwu_below(k, m, j),
    decreases j,
{
    if j > 0 {
        lemma_sum_below(v, k, m, j - 1);
        assert(v.take(j).drop_last() =~= v.take(j - 1));
        assert(v.take(j).last() == v[j - 1]);
    }
}

/// number of the `(m + k) choose k` rank combinations whose U value is less than `len`
///
/// Let `c_i(s)` be the number of combinations of `i` out of `m + i` ranks with a U value of `s`
/// (the coefficients of a Gaussian binomial). Splitting on whether the smallest or the largest
/// rank is part of the combination gives
/// `c_i(s) - c_i(s - i) = c_{i-1}(s) - c_{i-1}(s - (m + i))`,
/// so each `c_i` follows from `c_{i-1}` in place, with two passes.
fn mwu_count_below(k: usize, m: usize, len: usize) -> (r: i64)
    requires
        m >= 1, m + k < usize::MAX,
        mwu_binom((m + k) as nat, k as nat) <= i64::MAX,
    ensures
        r == mwu_below(k as int, m as int, len as int),
{
    if k == 0 || len == 0 {
        proof { lemma_below_base(0, m as int, len as int); }
        return if len > 0 { 1 } else { 0 };
    }

    // c_1: a single rank reaches each U value in 0..=m once
    let mut counts: Vec<i64> = vec![0i64; len];
    let ones = len.min(m + 1);
    for s in 0..ones
        invariant
            counts@.len() == len, ones <= len,
            forall|x: int| 0 <= x < len ==> #[trigger] counts@[x] == if x < s { 1int } else { 0int },
    {
        counts[s] = 1;
    }
    proof {
        assert forall|x: int| 0 <= x < len implies #[trigger] counts@[x] == mwu_ucount(1, m as int, x) by {
            lemma_ucount_one(m as int, x);
        }
    }

    for i in 2..k + 1
        invariant
            m >= 1, k >= 1, m + k < usize::MAX, len >= 1,
            mwu_binom((m + k) as nat, k as nat) <= i64::MAX,
            counts@.len() == len,
            forall|x: int| 0 <= x < len ==> #[trigger] counts@[x] == mwu_ucount(i - 1, m as int, x),
    {
        let ghost c0 = counts@;
        proof {
            lemma_binom_grows(m as nat, (i - 1) as nat, k as nat);
            lemma_binom_grows(m as nat, i as nat, k as nat);
            assert forall|x: int| mwu_ucount(i - 1, m as int, x) <= i64::MAX && #[trigger] mwu_ucount(i as int, m as int, x) <= i64::MAX by {
                lemma_count_bounds(i - 1, m as int, x);
                lemma_count_bounds(i as int, m as int, x);
            }
        }
        let mut s = len;
        while s > m + i
            invariant
                m >= 1, 2 <= i <= k, m + k < usize::MAX,
                s <= len, counts@.len() == len, c0.len() == len,
                forall|x: int| 0 <= x < len ==> 0 <= #[trigger] c0[x],
                forall|x: int| 0 <= x < len && (x < s || x < m + i) ==> #[trigger] counts@[x] == c0[x],
                forall|x: int| s <= x < len && x >= m + i ==> #[trigger] counts@[x] == c0[x] - c0[x - (m + i)],
            decreases s,
        {
            s -= 1;
            counts[s] -= counts[s - (m + i)];
        }
        let ghost d = counts@;
        proof {
            assert forall|x: int| 0 <= x < len implies
                #[trigger] d[x] + mwu_ucount(i as int, m as int, x - i) == mwu_ucount(i as int, m as int, x) by {
                lemma_ucount_step(i as int, m as int, x);
                if x >= m + i {
                    assert(c0[x - (m + i)] == mwu_ucount(i - 1, m as int, x - (m + i)));
                }
                assert(c0[x] == mwu_ucount(i - 1, m as int, x));
            }
        }
        for s in i..len
            invariant
                2 <= i, counts@.len() == len, d.len() == len,
                forall|x: int| #[trigger] mwu_ucount(i as int, m as int, x) <= i64::MAX,
                forall|x: int| 0 <= x < len ==>
                    #[trigger] d[x] + mwu_ucount(i as int, m as int, x - i) == mwu_ucount(i as int, m as int, x),
                forall|x: int| 0 <= x < s && x < len ==> #[trigger] counts@[x] == mwu_ucount(i as int, m as int, x),
                forall|x: int| s <= x < len ==> #[trigger] counts@[x] == d[x],
        {
            proof {
                assert(counts@[s as int] == d[s as int]);
                assert(counts@[s - i] == mwu_ucount(i as int, m as int, s - i));
                assert(mwu_ucount(i as int, m as int, s as int) <= i64::MAX);
            }
            counts[s] += counts[s - i];
        }
    }
    proof {
        assert forall|j: int| 0 <= j <= len implies
            0 <= #[trigger] vstd::std_specs::iter::i64_sum(counts@.take(j)) <= i64::MAX by {
            lemma_sum_below(counts@, k as int, m as int, j);
            lemma_count_bounds(k as int, m as int, j);
        }
        assert(counts@.as_ref().unref() =~= counts@);
        assert(counts@.take(len as int) =~= counts@);
        lemma_sum_below(counts@, k as int, m as int, len as int);
    }
    counts.iter().sum()
}

/// fraction of the `(m + k) choose k` rank combinations whose U value is less than `len`
///
/// Floating point version of `mwu_count_below` for sample sizes where the counts do not fit an
/// integer. Only adds non-negative terms, so that the relative error stays small.
fn mwu_fraction_below(k: usize, m: usize, len: usize) -> f64
    requires
        k + m < usize::MAX,
        (k + 1) * len <= usize::MAX,
{
    // rows[i * len + s]: probability of U = s when i ranks are drawn out of i + j
    let mut rows: Vec<f64> = vec![0.0f64; (k + 1) * len];
    if len == 0 {
        return 0.0;
    }
    for i in 0..k + 1
        invariant
            rows@.len() == (k + 1) * len, (k + 1) * len <= usize::MAX, len >= 1,
    {
        assert(i * len < (k + 1) * len) by (nonlinear_arith) requires i < k + 1, len >= 1;
        rows[i * len] = 1.0;
    }
    for j in 1..m + 1
        invariant
            rows@.len() == (k + 1) * len, (k + 1) * len <= usize::MAX, len >= 1, k + m < usize::MAX,
    {
        for i in 1..k + 1
            invariant
                rows@.len() == (k + 1) * len, (k + 1) * len <= usize::MAX, len >= 1, k + m < usize::MAX,
                1 <= j <= m,
        {
            let with_largest = i as f64 / (i + j) as f64;
            let without_largest = j as f64 / (i + j) as f64;
            assert((i - 1) * len + len == i * len) by (nonlinear_arith);
            assert(i * len + len <= (k + 1) * len) by (nonlinear_arith) requires i <= k;
            let row = i * len;
            let prev = row - len;
            for s in 0..len
                invariant
                    rows@.len() == (k + 1) * len, prev + len == row, row + len <= rows@.len(),
                    rows@.len() <= usize::MAX,
            {
                let mut p = rows[row + s] * without_largest;
                if s >= j {
                    p = p + with_largest * rows[prev + (s - j)];
                }
                rows[row + s] = p;
            }
        }
    }
    assert(k * len + len == (k + 1) * len) by (nonlinear_arith);
    let mut sum = 0.0;
    for s in 0..len
        invariant
            rows@.len() == k * len + len, rows@.len() <= usize::MAX,
    {
        sum = sum + rows[k * len + s];
    }
    sum
}

fn calc_mwu_exact_pvalue(u: f64, n1: usize, n2: usize) -> (r: f64)
    requires
        n1 >= 1,
        n2 >= 1,
        mwu_total(n1 as int, n2 as int) <= 0x7fff_ffff,
    ensures
        same(r, mwu_pvalue(u, n1 as int, n2 as int)),
{
    let k = n1.min(n2);
    let m = n1.max(n2);
    proof {
        assert(k == mwu_k(n1 as int, n2 as int) && k + m == n1 + n2);
        lemma_binom_lower(k as nat, m as nat);
        assert(k * m + 1 >= k + m) by (nonlinear_arith) requires k >= 1, m >= 1;
        assert(mwu_total(n1 as int, n2 as int) == mwu_binom((m + k) as nat, k as nat));
    }

    // U values range over 0..=k * m, those in threshold..=k * m are at least U (observed)
    let max = k * m;
    let threshold = mwu_threshold(u, max);

    // the distribution of U is symmetric, so count in the shorter tail
    let below = threshold;
    let at_least = max + 1 - threshold;
    let upper = at_least <= below;
    let len = if upper { at_least } else { below };
    proof {
        let t = threshold as int;
        let base = k - (k * (k + 1)) / 2;
        assert(k * (k + 1) == k * (k - 1) + 2 * k) by (nonlinear_arith);
        assert(k * (k - 1) % 2 == 0) by {
            let h = (k as int) / 2;
            if k % 2 == 0 {
                assert(k * (k - 1) == 2 * (h * (k - 1))) by (nonlinear_arith) requires k == 2 * h;
            } else {
                assert(k * (k - 1) == 2 * (k * h)) by (nonlinear_arith) requires k == 2 * h + 1;
            }
        }
        assert(0 * k == 0) by (nonlinear_arith);
        lemma_hits_below(u, 0, k + m, k as int, base, 0, t, max as int);
        lemma_below_symmetric(k as int, m as int, t);
        lemma_count_bounds(k as int, m as int, len as int);
        let c = mwu_binom((m + k) as nat, k as nat);
        assert(k * c <= 0x7fff_ffff * 0x7fff_ffff) by (nonlinear_arith)
            requires 0 <= k <= 0x7fff_ffff, 0 <= c <= 0x7fff_ffff;
    }

    // fraction of the universe of U values for which U (observed) is not larger
    let fraction = match mwu_combinations(k, m) {
        Some(total) => {
            let tail = mwu_count_below(k, m, len);
            let numerator = if upper { tail } else { total - tail };
            assert(numerator == mwu_count(u, n1 as int, n2 as int));
            numerator as f64 / total as f64
        }
        None => {
            let tail = mwu_fraction_below(k, m, len);
            if upper { tail } else { 1.0 - tail }
        }
    };
    if k == n1 {
        1.0 - fraction
    } else {
        // if n2 is the smaller sample, return back the compliment p-value
        fraction
    }
}

} // verus!

/// Perform a Mann-Whitney U (Wilcoxon rank-sum) test
///
/// Returns the U statistic (based on `x`) and p-value
///
/// # Remarks
///
/// For larger sample sizes, the Exact method can become computationally expensive. Per Wikipedia,
/// samples sizes (length of `x` + length of `y`) above 20 are approximated fairly well using the
/// asymptotic (normal) methods.
///
///
/// Implementation based on [wikipedia](https://en.wikipedia.org/wiki/Mann–Whitney_U_test)
/// while aligning to [scipy's](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.mannwhitneyu.html#scipy.stats.mannwhitneyu)
/// function header where possible. The scipy implementation was also used for testing and
/// validation. Includes the use of [Shier (2004)](https://www.statstutor.ac.uk/resources/uploaded/mannwhitney.pdf) for
/// testing and validation.
///
/// There are a few deviations from the scipy version including, not supporting calculation
/// of the value via permutation tests, not supporting calculation of the exact p-value
/// where input data includes ties, and not supporting the NaN policy due to being generic
/// on T which might not have NaN values.
///
/// # Examples
///
/// ```
/// use statrs::stats_tests::mannwhitneyu::{mannwhitneyu, MannWhitneyUMethod};
/// use statrs::stats_tests::Alternative;
///
/// // based on scipy example
/// let male = Vec::from([19, 22, 16, 29, 24]);
/// let female = Vec::from([20, 11, 17, 12]);
///
/// let (statistic, pvalue) = mannwhitneyu(
///     &male,
///     &female,
///     MannWhitneyUMethod::Automatic,
///     Alternative::TwoSided,
/// )
/// .unwrap();
/// ```
pub fn mannwhitneyu<T: PartialOrd + Clone>(
    x: &[T],
    y: &[T],
    method: MannWhitneyUMethod,
    alternative: Alternative,
) -> Result<(f64, f64), MannWhitneyUError> {
    let n1 = x.len();
    let n2 = y.len();

    if n1 == 0 || n2 == 0 {
        return Err(MannWhitneyUError::SampleTooSmall);
    }

    let mut x = x.to_vec();
    let mut y = y.to_vec();
    x.append(&mut y);

    let (ranks, t) = rankdata_mwu(x)?;
    // NOTE: in the case of ties (eg: x = &[1, 2, 3] and y = &[3, 4, 5]), the U statistic can be a float
    // (being #.5). When there are no ties, U will always be a whole number
    let r1 = ranks[..n1].iter().sum::<f64>();
    let u1 = r1 - (n1 * (n1 + 1) / 2) as f64;
    let u2 = (n1 * n2) as f64 - u1;

    // f is a factor to apply to the p-value in a two-sided test
    let (u, f) = match alternative {
        Alternative::Greater => (u1, 1),
        Alternative::Less => (u2, 1),
        Alternative::TwoSided => (u1.max(u2), 2),
    };

    let mut pvalue = match method {
        MannWhitneyUMethod::Automatic => {
            if (n1 > 8 && n2 > 8) || t.iter().any(|x| x > &1usize) {
                calc_mwu_asymptotic_pvalue(u, n1, n2, t, true)
            } else {
                calc_mwu_exact_pvalue(u, n1, n2)
            }
        }
        MannWhitneyUMethod::Exact => {
            if t.iter().any(|x| x > &1usize) {
                return Err(MannWhitneyUError::ExactMethodWithTiesInData);
            }
            calc_mwu_exact_pvalue(u, n1, n2)
        }
        MannWhitneyUMethod::AsymptoticInclContinuityCorrection => {
            calc_mwu_asymptotic_pvalue(u, n1, n2, t, true)
        }
        MannWhitneyUMethod::AsymptoticExclContinuityCorrection => {
            calc_mwu_asymptotic_pvalue(u, n1, n2, t, false)
        }
    };

    pvalue *= f as f64;
    pvalue = clamp(pvalue, 0.0, 1.0);

    Ok((u1, pvalue))
}

#[rustfmt::skip]
#[cfg(test)]
mod tests {
    use super::*;
    use crate::prec;

    #[test]
    fn test_wikipedia_example() {
        // Replicate example from https://en.wikipedia.org/wiki/Mann–Whitney_U_test#Illustration_of_calculation_methods
        let data = "THHHHHTTTTTH";
        let mut x = Vec::new();
        let mut y = Vec::new();

        for (i, c) in data.chars().enumerate() {
            if c == 'T' {
                x.push(i + 1)
            } else {
                y.push(i + 1)
            }
        }
        let (statistic, _) = mannwhitneyu(
            &x,
            &y,
            MannWhitneyUMethod::AsymptoticInclContinuityCorrection,
            Alternative::Less,
        )
        .unwrap();
        assert_eq!(statistic, 25.0);

        let (statistic, _) = mannwhitneyu(
            &y,
            &x,
            MannWhitneyUMethod::AsymptoticInclContinuityCorrection,
            Alternative::Greater,
        )
        .unwrap();
        assert_eq!(statistic, 11.0);
    }

    #[test]
    fn test_scipy_example() {
        // Test against scipy function including the documentation example
        // https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.mannwhitneyu.html
        // as well as additional validations comparing to examples run in python
        let male = Vec::from([19, 22, 16, 29, 24]);
        let female = Vec::from([20, 11, 17, 12]);

        let (statistic, pvalue) = mannwhitneyu(
            &male,
            &female,
            MannWhitneyUMethod::Automatic,
            Alternative::TwoSided,
        )
        .unwrap();
        assert_eq!(statistic, 17.0);
        prec::assert_abs_diff_eq!(pvalue, 0.1111111111111111);

        let (statistic, _) = mannwhitneyu(
            &female,
            &male,
            MannWhitneyUMethod::Automatic,
            Alternative::TwoSided,
        )
        .unwrap();
        assert_eq!(statistic, 3.0);

        let (statistic, pvalue) = mannwhitneyu(
            &male,
            &female,
            MannWhitneyUMethod::AsymptoticInclContinuityCorrection,
            Alternative::TwoSided,
        )
        .unwrap();
        assert_eq!(statistic, 17.0);
        prec::assert_abs_diff_eq!(pvalue, 0.11134688653314041);

        // not in scipy's official example but testing other variations against python output
        let (_, pvalue) = mannwhitneyu(
            &male,
            &female,
            MannWhitneyUMethod::AsymptoticExclContinuityCorrection,
            Alternative::Less,
        )
        .unwrap();
        prec::assert_abs_diff_eq!(pvalue, 0.95679463351315);

        let (_, pvalue) =
            mannwhitneyu(&male, &female, MannWhitneyUMethod::Exact, Alternative::Less).unwrap();
        prec::assert_abs_diff_eq!(pvalue, 0.9682539682539683);

        let (_, pvalue) = mannwhitneyu(
            &male,
            &female,
            MannWhitneyUMethod::AsymptoticInclContinuityCorrection,
            Alternative::Greater,
        )
        .unwrap();
        prec::assert_abs_diff_eq!(pvalue, 0.055673443266570206);

        let (statistic, pvalue) = mannwhitneyu(
            &[1],
            &[2],
            MannWhitneyUMethod::AsymptoticInclContinuityCorrection,
            Alternative::Less,
        )
        .unwrap();
        assert_eq!(statistic, 0.0);
        prec::assert_abs_diff_eq!(pvalue, 0.5);

        // larger deviation from scipy logic for exact so double check here
        // also check usage with floats
        let x = &[5.0, 2.0, 7.0, 8.0, 9.0, 3.0, 11.0, 12.0];
        let y = &[1.0, 6.0, 10.0, 4.0];

        let (statistic, pvalue) =
            mannwhitneyu(x, y, MannWhitneyUMethod::Exact, Alternative::Greater).unwrap();
        assert_eq!(statistic, 21.0);
        prec::assert_abs_diff_eq!(pvalue, 0.23030303030303031);

        let (statistic, pvalue) =
            mannwhitneyu(x, y, MannWhitneyUMethod::Exact, Alternative::Less).unwrap();
        assert_eq!(statistic, 21.0);
        prec::assert_abs_diff_eq!(pvalue, 0.8161616161616161);

        let (statistic, pvalue) =
            mannwhitneyu(x, y, MannWhitneyUMethod::Exact, Alternative::TwoSided).unwrap();
        assert_eq!(statistic, 21.0);
        prec::assert_abs_diff_eq!(pvalue, 0.46060606060606063);

        let (statistic, pvalue) = mannwhitneyu(
            &[1, 1],
            &[1, 1, 1],
            MannWhitneyUMethod::AsymptoticInclContinuityCorrection,
            Alternative::TwoSided,
        )
        .unwrap();
        assert_eq!(statistic, 3.0);
        prec::assert_abs_diff_eq!(pvalue, 1.0);
    }

    #[test]
    fn test_bad_data_nan() {
        let male = Vec::from([19.0, 22.0, 16.0, 29.0, 24.0, f64::NAN]);
        let female = Vec::from([20.0, 11.0, 17.0, 12.0]);

        let result = mannwhitneyu(
            &male,
            &female,
            MannWhitneyUMethod::Automatic,
            Alternative::TwoSided,
        );
        assert_eq!(result, Err(MannWhitneyUError::UncomparableData));
    }
    #[test]
    fn test_bad_data_sample_too_small() {
        let result = mannwhitneyu(
            &[],
            &[1, 2, 3],
            MannWhitneyUMethod::Automatic,
            Alternative::TwoSided,
        );
        assert_eq!(result, Err(MannWhitneyUError::SampleTooSmall));

        let result = mannwhitneyu::<i32>(
            &[],
            &[],
            MannWhitneyUMethod::Automatic,
            Alternative::TwoSided,
        );
        assert_eq!(result, Err(MannWhitneyUError::SampleTooSmall));
    }
    #[test]
    fn test_bad_data_exact_with_ties() {
        let result = mannwhitneyu(
            &[1, 2],
            &[1, 2, 3],
            MannWhitneyUMethod::Exact,
            Alternative::TwoSided,
        );
        assert_eq!(result, Err(MannWhitneyUError::ExactMethodWithTiesInData));
    }
    #[test]
    fn test_automatic_asymptotic() {
        // compare to running same inputs in scipy
        // both samples len > 8
        let (statistic, pvalue) = mannwhitneyu(
            &[19, 22, 16, 29, 24, 28, 7, 10, 30],
            &[20, 11, 17, 12, 5, 31, 18, 2, 34],
            MannWhitneyUMethod::Automatic,
            Alternative::TwoSided,
        )
        .unwrap();
        assert_eq!(statistic, 49.0);
        prec::assert_abs_diff_eq!(pvalue, 0.47992869214595724);

        // ties in data
        let (statistic, pvalue) = mannwhitneyu(
            &[1, 2, 3, 4, 5, 6],
            &[6, 7, 8, 9, 10],
            MannWhitneyUMethod::Automatic,
            Alternative::TwoSided,
        )
        .unwrap();
        assert_eq!(statistic, 0.5);
        prec::assert_abs_diff_eq!(pvalue, 0.010411098147110422);
    }
    #[test]
    fn test_rankdata_mwu() {
        let data = Vec::from([1, 4, 3]);
        let (rank, t) = rankdata_mwu(data).expect("data is good");
        assert_eq!(rank, Vec::from([1.0, 3.0, 2.0]));
        assert_eq!(t, Vec::from([1, 1, 1]));

        let data = Vec::from([4.0, 2.0, 2.0, 1.0]);
        let (rank, t) = rankdata_mwu(data).expect("data is good");
        assert_eq!(rank, Vec::from([4.0, 2.5, 2.5, 1.0]));
        assert_eq!(t, Vec::from([1, 2, 0, 1,]));

        let data = Vec::from([1, 2, 2, 2, 3]);
        let (rank, t) = rankdata_mwu(data).expect("data is good");
        assert_eq!(rank, Vec::from([1.0, 3.0, 3.0, 3.0, 5.0]));
        assert_eq!(t, Vec::from([1, 3, 0, 0, 1]));
    }
    #[test]
    fn test_calc_mwu_exact_pvalue() {
        let pvalue = calc_mwu_exact_pvalue(4.0, 3, 2);
        prec::assert_abs_diff_eq!(pvalue, 0.4);
        let pvalue = calc_mwu_exact_pvalue(4.0, 2, 3);
        prec::assert_abs_diff_eq!(pvalue, 0.6);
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
    /// One call of `mannwhitneyu`. `method`: 0 Automatic, 1 Exact, 2 Asymptotic with and
    /// 3 without continuity correction. `alt`: 0 TwoSided, 1 Less, 2 Greater.
    #[derive(Clone, Debug)]
    pub struct VoptIn { x: Vec<f64>, y: Vec<f64>, method: u8, alt: u8 }
    type VoptOut = Result<(f64, f64), MannWhitneyUError>;

    /// Number of combinations the exact method enumerates, saturating.
    fn vopt_combinations(n1: usize, n2: usize) -> u64 {
        let (k, m) = (n1.min(n2) as u64, n1.max(n2) as u64);
        let mut c = 1u64;
        for i in 1..=k {
            c = match c.checked_mul(m + i) { Some(v) => v / i, None => return u64::MAX };
        }
        c
    }

    fn vopt_pre(x: &VoptIn) -> bool {
        // The exact method counts combinations in an i32; the bound also keeps runs short.
        x.method < 4 && x.alt < 3
            && (x.method >= 2 || vopt_combinations(x.x.len(), x.y.len()) <= 1_000_000)
    }

    fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn {
        if realistic {
            // Small-sample studies of continuous measurements: the exact method applies.
            let (n1, n2, method) = if rng.below(4) != 0 {
                let a = 4 + rng.below(5) as usize; // 4..=8
                let b = 4 + rng.below(9) as usize; // 4..=12
                if rng.below(2) == 0 { (a, b, 0) } else { (b, a, 0) }
            } else {
                (4 + rng.below(7) as usize, 4 + rng.below(7) as usize, 1)
            };
            let shift = rng.below(3) as f64 * 4.0;
            let mut draw = |n: usize, mu: f64| -> Vec<f64> {
                (0..n).map(|_| {
                    let z: f64 = (0..4).map(|_| (rng.next_u64() >> 11) as f64 / (1u64 << 53) as f64).sum();
                    mu + 10.0 * (z - 2.0)
                }).collect()
            };
            let x = draw(n1, 50.0 + shift);
            let y = draw(n2, 50.0);
            let alt = match rng.below(4) { 0 => 1, 1 => 2, _ => 0 };
            return VoptIn { x, y, method, alt };
        }
        let method = [0u8, 1, 1, 1, 0, 1, 2, 3][rng.below(8) as usize];
        let alt = rng.below(3) as u8;
        let (mut n1, mut n2) = match rng.below(8) {
            0 => (rng.below(3) as usize, rng.below(4) as usize),
            1 => (1, 1 + rng.below(120) as usize),
            2 => (2, 1 + rng.below(60) as usize),
            3 => (3, 1 + rng.below(30) as usize),
            4 => { let k = 1 + rng.below(8) as usize; (k, k) }
            _ => (1 + rng.below(9) as usize, 1 + rng.below(9) as usize),
        };
        if rng.below(2) == 0 { std::mem::swap(&mut n1, &mut n2); }
        let n = n1 + n2;
        // Distinct values, in one of several arrangements, so that u covers its whole range.
        let mut v: Vec<f64> = (0..n).map(|i| i as f64 - 3.0).collect();
        match rng.below(5) {
            0 => {}
            1 => v.reverse(),
            2 => {
                // nearly separated samples
                let (i, j) = (rng.below(n as u64) as usize, rng.below(n as u64) as usize);
                if n > 0 { v.swap(i, j); }
            }
            _ => for i in (1..n).rev() { v.swap(i, rng.below(i as u64 + 1) as usize); },
        }
        if n > 0 {
            match rng.below(16) {
                0 => { let i = rng.below(n as u64) as usize; v[i] = f64::NAN; }
                1 => { let i = rng.below(n as u64) as usize; v[i] = v[0]; }
                2 => { let i = rng.below(n as u64) as usize; v[i] = f64::INFINITY; }
                3 => for a in v.iter_mut() { *a = (*a / 3.0).floor(); },
                _ => {}
            }
        }
        let y = v.split_off(n1);
        VoptIn { x: v, y, method, alt }
    }

    fn vopt_run(x: &mut VoptIn) -> VoptOut {
        let method = match x.method {
            0 => MannWhitneyUMethod::Automatic,
            1 => MannWhitneyUMethod::Exact,
            2 => MannWhitneyUMethod::AsymptoticInclContinuityCorrection,
            _ => MannWhitneyUMethod::AsymptoticExclContinuityCorrection,
        };
        let alt = match x.alt { 0 => Alternative::TwoSided, 1 => Alternative::Less, _ => Alternative::Greater };
        mannwhitneyu(&x.x, &x.y, method, alt)
    }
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
