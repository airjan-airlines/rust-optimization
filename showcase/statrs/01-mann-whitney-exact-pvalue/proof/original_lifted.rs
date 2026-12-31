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

/// `mwu_binom` (all = true) or `mwu_hits` (all = false): they satisfy the same take-or-skip step.
spec fn mwu_ways(all: bool, u: f64, lo: int, n: int, k: int, base: int) -> nat {
    if all { mwu_binom((n - lo) as nat, k as nat) } else { mwu_hits(u, lo, n, k as nat, base) }
}

/// Sum of the first j indices.
spec fn mwu_psum(s: Seq<usize>, j: int) -> int
    decreases j
{
    if j <= 0 { 0 } else { mwu_psum(s, j - 1) + s[j - 1] }
}

/// Weight of the combination s[0..k] itself.
spec fn mwu_leaf(all: bool, u: f64, n: int, k: int, s: Seq<usize>, b0: int) -> nat {
    mwu_ways(all, u, n, n, 0, b0 + mwu_psum(s, k))
}

/// Weight of the combinations that share s[0..j] and come lexicographically after s[0..k].
spec fn mwu_after(all: bool, u: f64, n: int, k: int, s: Seq<usize>, b0: int, j: int) -> nat
    decreases k - j
{
    if j >= k { 0 }
    else { mwu_after(all, u, n, k, s, b0, j + 1) + mwu_ways(all, u, s[j] + 1, n, k - j, b0 + mwu_psum(s, j)) }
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

/// The current combination and all later ones that share s[0..j], when s[j..k] = lo, lo + 1, ...
proof fn lemma_after_consecutive(all: bool, u: f64, n: int, k: int, s: Seq<usize>, b0: int, j: int, lo: int)
    requires
        0 <= j <= k <= s.len(),
        0 <= lo, lo + (k - j) <= n,
        forall|x: int| j <= x < k ==> #[trigger] s[x] == lo + (x - j),
    ensures
        mwu_after(all, u, n, k, s, b0, j) + mwu_leaf(all, u, n, k, s, b0) == mwu_ways(all, u, lo, n, k - j, b0 + mwu_psum(s, j)),
    decreases k - j,
{
    if j < k {
        assert(s[j] == lo);
        lemma_after_consecutive(all, u, n, k, s, b0, j + 1, lo + 1);
        assert(mwu_psum(s, j + 1) == mwu_psum(s, j) + lo);
        assert((n - lo - 1) as nat == (n - (lo + 1)) as nat);
    }
}

/// Nothing comes after a suffix that is at its maximum.
proof fn lemma_after_max(all: bool, u: f64, n: int, k: int, s: Seq<usize>, b0: int, j: int)
    requires
        0 <= j <= k <= s.len(), k <= n,
        forall|x: int| j <= x < k ==> #[trigger] s[x] == x + n - k,
    ensures mwu_after(all, u, n, k, s, b0, j) == 0,
    decreases k - j,
{
    if j < k {
        lemma_after_max(all, u, n, k, s, b0, j + 1);
        assert(s[j] == j + n - k);
        lemma_binom_zero((n - (s[j] + 1)) as nat, (k - j) as nat);
        lemma_hits_zero(u, s[j] + 1, n, (k - j) as nat, b0 + mwu_psum(s, j));
    }
}

proof fn lemma_psum_same(s: Seq<usize>, t: Seq<usize>, j: int)
    requires forall|x: int| 0 <= x < j ==> #[trigger] s[x] == t[x],
    ensures mwu_psum(s, j) == mwu_psum(t, j),
    decreases j,
{
    if j > 0 { lemma_psum_same(s, t, j - 1); assert(s[j - 1] == t[j - 1]); }
}

proof fn lemma_after_prefix(all: bool, u: f64, n: int, k: int, s: Seq<usize>, t: Seq<usize>, b0: int, i: int, j: int)
    requires
        0 <= j <= i < k,
        forall|x: int| 0 <= x < i ==> #[trigger] s[x] == t[x],
        mwu_after(all, u, n, k, s, b0, i) == mwu_after(all, u, n, k, t, b0, i) + mwu_leaf(all, u, n, k, t, b0),
    ensures
        mwu_after(all, u, n, k, s, b0, j) == mwu_after(all, u, n, k, t, b0, j) + mwu_leaf(all, u, n, k, t, b0),
    decreases i - j,
{
    if j < i {
        lemma_after_prefix(all, u, n, k, s, t, b0, i, j + 1);
        lemma_psum_same(s, t, j);
        assert(s[j] == t[j]);
    }
}

/// t is the lexicographic successor of s.
proof fn lemma_next(all: bool, u: f64, n: int, k: int, s: Seq<usize>, t: Seq<usize>, b0: int, i: int)
    requires
        0 <= i < k <= n, k <= s.len(), k <= t.len(),
        s[i] < i + n - k,
        forall|x: int| i < x < k ==> #[trigger] s[x] == x + n - k,
        forall|x: int| 0 <= x < i ==> #[trigger] t[x] == s[x],
        forall|x: int| i <= x < k ==> #[trigger] t[x] == s[i] + 1 + (x - i),
    ensures
        mwu_after(all, u, n, k, s, b0, 0) == mwu_after(all, u, n, k, t, b0, 0) + mwu_leaf(all, u, n, k, t, b0),
{
    lemma_after_max(all, u, n, k, s, b0, i + 1);
    lemma_after_consecutive(all, u, n, k, t, b0, i, s[i] + 1);
    lemma_psum_same(s, t, i);
    lemma_after_prefix(all, u, n, k, s, t, b0, i, 0);
}

proof fn lemma_psum_bounds(s: Seq<usize>, n: int, k: int, j: int)
    requires
        0 <= j <= k <= n, k <= s.len(),
        forall|x: int| 0 <= x < k ==> x <= #[trigger] s[x] <= x + n - k,
    ensures
        j * (j - 1) <= 2 * mwu_psum(s, j) <= j * (j - 1) + 2 * (j * (n - k)),
    decreases j,
{
    if j > 0 {
        lemma_psum_bounds(s, n, k, j - 1);
        assert(j - 1 <= s[j - 1] <= j - 1 + n - k);
        assert(j * (j - 1) == (j - 1) * (j - 2) + 2 * (j - 1)) by (nonlinear_arith);
        assert(j * (n - k) == (j - 1) * (n - k) + (n - k)) by (nonlinear_arith);
    } else {
        assert(j * (j - 1) == 0 && j * (n - k) == 0) by (nonlinear_arith) requires j == 0;
    }
}

proof fn lemma_sum_is_psum(s: Seq<usize>, j: int)
    requires 0 <= j <= s.len(),
    ensures s.take(j).fold_left(0int, |sum: int, value: usize| sum + value) == mwu_psum(s, j),
    decreases j,
{
    if j > 0 {
        lemma_sum_is_psum(s, j - 1);
        assert(s.take(j).drop_last() =~= s.take(j - 1));
        assert(s.take(j).last() == s[j - 1]);
    }
}

fn calc_mwu_exact_pvalue(u: f64, n1: usize, n2: usize) -> (r: f64)
    requires
        n1 >= 1,
        n2 >= 1,
        mwu_total(n1 as int, n2 as int) <= 0x7fff_ffff,
    ensures
        same(r, mwu_pvalue(u, n1 as int, n2 as int)),
{
    let ghost gk = mwu_k(n1 as int, n2 as int);
    let ghost gm = n1 + n2 - gk;
    let ghost gt = mwu_total(n1 as int, n2 as int);
    proof {
        lemma_binom_lower(gk as nat, gm as nat);
        assert(gk * gm + 1 >= gk + gm) by (nonlinear_arith) requires gk >= 1, gm >= 1;
        assert(gk * gk <= gk * gm) by (nonlinear_arith) requires 1 <= gk <= gm;
        assert(gk <= 46340) by (nonlinear_arith) requires gk * gk <= 0x7fff_ffff, gk >= 0;
        assert(gk * (gk + 1) == gk * gk + gk) by (nonlinear_arith);
        assert(gk * (gk - 1) == gk * gk - gk) by (nonlinear_arith);
    }
    let n = n1 + n2;
    let k = n1.min(n2); // use the smaller of the two for less combinations to go through
    let mut a: Vec<usize> = (0..n).collect();

    // placeholder for number of times U (observed) is smaller than the universe of U values
    let mut numerator = 0;
    let mut total = 0; // total combinations (universe of U values)

    let ghost b0 = k - (k * (k + 1)) / 2;
    proof {
        assert(forall|x: int| 0 <= x < n ==> #[trigger] a@[x] == x);
        lemma_after_consecutive(false, u, n as int, k as int, a@, b0, 0, 0);
        lemma_after_consecutive(true, u, n as int, k as int, a@, b0, 0, 0);
    }

    loop
        invariant_except_break
            numerator + mwu_after(false, u, n as int, k as int, a@, b0, 0) + mwu_leaf(false, u, n as int, k as int, a@, b0)
                == mwu_hits(u, 0, n as int, k as nat, b0),
            total + mwu_after(true, u, n as int, k as int, a@, b0, 0) + mwu_leaf(true, u, n as int, k as int, a@, b0) == gt,
        invariant
            k == gk, n == gk + gm, 1 <= k <= n, n <= 0x7fff_ffff, k <= 46340,
            gk * gm + 1 <= 0x7fff_ffff,
            gk * (gk + 1) == gk * gk + gk, gk * (gk - 1) == gk * gk - gk, gk * gk <= gk * gm,
            gt == mwu_binom(n as nat, k as nat), gt <= 0x7fff_ffff,
            b0 == k - (k * (k + 1)) / 2,
            a@.len() == n,
            forall|x: int| 0 <= x < k ==> x <= #[trigger] a@[x] <= x + n - k,
            0 <= numerator <= total,
        ensures
            numerator == mwu_hits(u, 0, n as int, k as nat, b0),
            total == gt,
        decreases gt - total,
    {
        proof {
            lemma_psum_bounds(a@, n as int, k as int, k as int);
            lemma_sum_is_psum(a@, k as int);
            assert(a@.subrange(0, k as int) =~= a@.take(k as int));
            assert(a@.take(k as int).as_ref().unref() =~= a@.take(k as int));
            assert(gk * (n - k) == gk * gm) by (nonlinear_arith) requires n - k == gm;
            assert(mwu_leaf(true, u, n as int, k as int, a@, b0) == 1);
        }
        let ghost s = a@;
        // calculate the number of times the hypothesis is rejected
        //
        // add k since index 0 all the indices need to be shifted by 1 to represent ranks
        let r1 = a[0..k].iter().sum::<usize>() + k;
        let u_generic = r1 - (k * (k + 1)) / 2;
        if u <= (u_generic as f64) {
            numerator += 1;
        }
        total += 1;

        // handle generating the next combination of n choose k (non-recursively)
        //
        // figure out the right most index g
        let mut i = k;
        while i > 0
            invariant_except_break
                forall|x: int| i <= x < k ==> #[trigger] a@[x] == x + n - k,
            invariant
                i <= k <= n, n <= 0x7fff_ffff, a@.len() == n, 1 <= k,
            ensures
                i < k,
                forall|x: int| i < x < k ==> #[trigger] a@[x] == x + n - k,
                a@[i as int] != i + n - k || i == 0,
            decreases i,
        {
            i -= 1;
            if a[i] != i + n - k {
                break;
            }
        }

        // all combinations have been generated since the first index is at its max value
        if i == 0 && a[i] == n - k {
            proof {
                lemma_after_max(false, u, n as int, k as int, a@, b0, 0);
                lemma_after_max(true, u, n as int, k as int, a@, b0, 0);
            }
            break;
        }

        a[i] += 1;

        for j in i + 1..k
            invariant
                i < k <= n, n <= 0x7fff_ffff, a@.len() == n, s.len() == n,
                s[i as int] < i + n - k,
                forall|x: int| 0 <= x < i ==> #[trigger] a@[x] == s[x],
                forall|x: int| i <= x < j ==> #[trigger] a@[x] == s[i as int] + 1 + (x - i),
        {
            a[j] = a[j - 1] + 1;
        }
        proof {
            lemma_next(false, u, n as int, k as int, s, a@, b0, i as int);
            lemma_next(true, u, n as int, k as int, s, a@, b0, i as int);
            assert(i <= s[i as int]);
            assert forall|x: int| 0 <= x < k implies x <= #[trigger] a@[x] <= x + n - k by {
                if x < i { assert(a@[x] == s[x]); }
            }
        }
    }

    if k == n1 {
        1.0 - numerator as f64 / total as f64
    } else {
        // if k was set to n2, return back the compliment p-value
        numerator as f64 / total as f64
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
