use crate::distribution::{Discrete, DiscreteCDF};
use crate::function::{beta, factorial};
use crate::statistics::*;
#[allow(unused_imports)]
use crate::vopt_ieee64::*;
#[cfg(not(feature = "std"))]
use num_traits::Float as _;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

broadcast use group_ieee64;

/// always true; only the trigger of the `exists` in the contracts: assert(binent_wit(v)) names the witness v
pub open spec fn binent_wit(s: f64) -> bool { true }

/// p is exactly 0 or 1 (or -0.0): the distribution is a point mass and the entropy is 0.
pub open spec fn binent_degenerate(p: f64) -> bool { cmp_eq(p, 0.0f64) || cmp_eq(p, 1.0f64) }

/// value of the black box ln_factorial(x)
pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;
pub open spec fn binent_lnfact(x: u64) -> f64 { canon(vopt_box_ln_factorial(x)) }

/// the float pmf(k) for 0 < p < 1, k <= n: exp((ln_binomial(n, k) + k * ln p) + (n - k) * ln(1 - p))
pub open spec fn binent_pmf(p: f64, n: u64, k: int) -> f64 {
    fexp(fadd(
        fadd(
            fsub(fsub(binent_lnfact(n), binent_lnfact(k as u64)), binent_lnfact((n - k) as u64)),
            fmul(ffrom_int(k), fln(p))),
        fmul(ffrom_int(n - k), fln(fsub(1.0f64, p)))))
}

/// the original's accumulator after the terms 0..m, bit for bit
pub open spec fn binent_fold(p: f64, n: u64, m: nat) -> f64
    decreases m
{
    if m == 0 { 0.0f64 } else {
        let acc = binent_fold(p, n, (m - 1) as nat);
        let q = binent_pmf(p, n, m - 1);
        if cmp_eq(q, 0.0f64) { acc } else { fsub(acc, fmul(q, fln(q))) }
    }
}

/// exact real product q * ln(q) of the float values q = pmf(k) and ln(q); zero when q is zero
pub open spec fn binent_term(p: f64, n: u64, k: int) -> real {
    let q = binent_pmf(p, n, k);
    if cmp_eq(q, 0.0f64) { 0 as real } else { fval(q) * fval(fln(q)) }
}
/// exact sum of the terms 0..m
pub open spec fn binent_sum(p: f64, n: u64, m: nat) -> real
    decreases m
{ if m == 0 { 0 as real } else { binent_sum(p, n, (m - 1) as nat) + binent_term(p, n, m - 1) } }
/// exact sum of the magnitudes of the terms 0..m
pub open spec fn binent_abs(p: f64, n: u64, m: nat) -> real
    decreases m
{ if m == 0 { 0 as real } else { binent_abs(p, n, (m - 1) as nat) + rabs(binent_term(p, n, m - 1)) } }

/// term k is skipped (pmf is zero), or pmf(k) and its ln are finite and of sane size
/// (true ranges: pmf about [0, 1], ln about [-746, 710])
pub open spec fn binent_term_ok(p: f64, n: u64, k: int) -> bool {
    let q = binent_pmf(p, n, k);
    cmp_eq(q, 0.0f64) || (fin(q) && fin(fln(q))
        && rabs(fval(q)) <= (1000000 as real) && rabs(fval(fln(q))) <= (1000000 as real))
}
/// at most 2^50 trials and every term ok: a relative error analysis applies
pub open spec fn binent_regular(p: f64, n: u64) -> bool {
    n <= 1125899906842624 && forall|k: int| 0 <= k <= n ==> #[trigger] binent_term_ok(p, n, k)
}
/// 2 (n+2) U sum|q ln q|, plus 2 (n+2) ETA for products that underflow
pub open spec fn binent_err(p: f64, n: u64) -> real {
    (2 as real) * ((n + 2) as real) * (U() * binent_abs(p, n, (n + 1) as nat) + ETA())
}
/// private fields of `Binomial`, readable in its public contracts (added by vopt)
pub closed spec fn vopt_field_Binomial_n(x: Binomial) -> u64 { x.n }
pub closed spec fn vopt_field_Binomial_p(x: Binomial) -> f64 { x.p }

} // verus!

verus! {

/// Implements the
/// [Binomial](https://en.wikipedia.org/wiki/Binomial_distribution)
/// distribution
///
/// # Examples
///
/// ```
/// use statrs::distribution::{Binomial, Discrete};
/// use statrs::statistics::Distribution;
///
/// let n = Binomial::new(0.5, 5).unwrap();
/// assert_eq!(n.mean().unwrap(), 2.5);
/// assert_eq!(n.pmf(0), 0.03125);
/// assert_eq!(n.pmf(3), 0.3125);
/// ```
#[derive(Copy, Clone, PartialEq, Debug)]
pub struct Binomial {
    p: f64,
    n: u64,
}

} // verus!

/// Represents the errors that can occur when creating a [`Binomial`].
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[non_exhaustive]
pub enum BinomialError {
    /// The probability is NaN or not in `[0, 1]`.
    ProbabilityInvalid,
}

impl core::fmt::Display for BinomialError {
    #[cfg_attr(coverage_nightly, coverage(off))]
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        match self {
            BinomialError::ProbabilityInvalid => write!(f, "Probability is NaN or not in [0, 1]"),
        }
    }
}

impl core::error::Error for BinomialError {}

impl Binomial {
    /// Constructs a new binomial distribution
    /// with a given `p` probability of success of `n`
    /// trials.
    ///
    /// # Errors
    ///
    /// Returns an error if `p` is `NaN`, less than `0.0`,
    /// greater than `1.0`, or if `n` is less than `0`
    ///
    /// # Examples
    ///
    /// ```
    /// use statrs::distribution::Binomial;
    ///
    /// let mut result = Binomial::new(0.5, 5);
    /// assert!(result.is_ok());
    ///
    /// result = Binomial::new(-0.5, 5);
    /// assert!(result.is_err());
    /// ```
    pub fn new(p: f64, n: u64) -> Result<Binomial, BinomialError> {
        if p.is_nan() || !(0.0..=1.0).contains(&p) {
            Err(BinomialError::ProbabilityInvalid)
        } else {
            Ok(Binomial { p, n })
        }
    }

    /// Returns the probability of success `p` of
    /// the binomial distribution.
    ///
    /// # Examples
    ///
    /// ```
    /// use statrs::distribution::Binomial;
    ///
    /// let n = Binomial::new(0.5, 5).unwrap();
    /// assert_eq!(n.p(), 0.5);
    /// ```
    pub fn p(&self) -> f64 {
        self.p
    }

    /// Returns the number of trials `n` of the
    /// binomial distribution.
    ///
    /// # Examples
    ///
    /// ```
    /// use statrs::distribution::Binomial;
    ///
    /// let n = Binomial::new(0.5, 5).unwrap();
    /// assert_eq!(n.n(), 5);
    /// ```
    pub fn n(&self) -> u64 {
        self.n
    }
}

#[cfg(feature = "rand")]
mod sampling;
#[cfg(feature = "rand")]
pub use sampling::{BinomialAlgorithm, BinomialAlgorithmError, BinomialSampler};

impl core::fmt::Display for Binomial {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Bin({},{})", self.p, self.n)
    }
}

impl DiscreteCDF<u64, f64> for Binomial {
    /// Calculates the cumulative distribution function for the
    /// binomial distribution at `x`
    ///
    /// # Formula
    ///
    /// ```text
    /// I_(1 - p)(n - x, 1 + x)
    /// ```
    ///
    /// where `I_(x)(a, b)` is the regularized incomplete beta function
    fn cdf(&self, x: u64) -> f64 {
        if x >= self.n {
            1.0
        } else {
            let k = x;
            beta::beta_reg((self.n - k) as f64, k as f64 + 1.0, 1.0 - self.p)
        }
    }

    /// Calculates the survival function for the
    /// binomial distribution at `x`
    ///
    /// # Formula
    ///
    /// ```text
    /// I_(p)(x + 1, n - x)
    /// ```
    ///
    /// where `I_(x)(a, b)` is the regularized incomplete beta function
    fn sf(&self, x: u64) -> f64 {
        if x >= self.n {
            0.0
        } else {
            let k = x;
            beta::beta_reg(k as f64 + 1.0, (self.n - k) as f64, self.p)
        }
    }
}

impl Min<u64> for Binomial {
    /// Returns the minimum value in the domain of the
    /// binomial distribution representable by a 64-bit
    /// integer
    ///
    /// # Formula
    ///
    /// ```text
    /// 0
    /// ```
    fn min(&self) -> u64 {
        0
    }
}

impl Max<u64> for Binomial {
    /// Returns the maximum value in the domain of the
    /// binomial distribution representable by a 64-bit
    /// integer
    ///
    /// # Formula
    ///
    /// ```text
    /// n
    /// ```
    fn max(&self) -> u64 {
        self.n
    }
}

verus! {

/// one step of the original's loop: accumulator `acc`, term `k`, new accumulator `r`
pub open spec fn binent_step(p: f64, n: u64, acc: f64, k: int, r: f64) -> bool {
    let q = binent_pmf(p, n, k);
    if cmp_eq(q, 0.0f64) { r == acc } else { canon(r) == fsub(acc, fmul(q, fln(q))) }
}

proof fn lemma_binent_step(p: f64, n: u64, acc: f64, k: nat, r: f64)
    requires
        same(acc, binent_fold(p, n, k)),
        binent_step(p, n, acc, k as int, r),
    ensures
        same(r, binent_fold(p, n, k + 1)),
{
}

proof fn lemma_binent_steps(p: f64, n: u64, bs: Seq<f64>, j: nat)
    requires
        j < bs.len(),
        bs[0] == 0.0f64,
        forall|i: int| 0 <= i < bs.len() - 1 ==> binent_step(p, n, bs[i], i, #[trigger] bs[i + 1]),
    ensures
        same(bs[j as int], binent_fold(p, n, j)),
    decreases j,
{
    if j > 0 {
        lemma_binent_steps(p, n, bs, (j - 1) as nat);
        assert(binent_step(p, n, bs[j - 1], j - 1, bs[(j - 1) + 1]));
        lemma_binent_step(p, n, bs[j - 1], (j - 1) as nat, bs[j as int]);
    }
}

/// A fold over `0..n + 1` whose closure performs `binent_step` computes `binent_fold`.
broadcast proof fn lemma_binent_fold_post<F: FnMut(f64, u64) -> f64>(
    items: Seq<u64>, produces: Seq<bool>, f: F, r: f64, p: f64, n: u64,
)
    requires
        #[trigger] vstd::std_specs::iter::fold_post(items, produces, 0.0f64, f, r),
        items.len() == n + 1,
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] == i,
        forall|acc: f64, x: u64, o: f64| x <= n && #[trigger] f.ensures((acc, x), o)
            ==> binent_step(p, n, acc, x as int, o),
    ensures
        same(r, #[trigger] binent_fold(p, n, (n + 1) as nat)),
{
    let bs = choose|bs: Seq<f64>| #![trigger bs.len()]
        vstd::std_specs::iter::fold_prefix(items, produces, 0.0f64, f, bs)
        && bs.len() == items.len() + 1 && r == bs.last();
    assert forall|i: int| 0 <= i < bs.len() - 1 implies binent_step(p, n, bs[i], i, #[trigger] bs[i + 1]) by {
        assert(items[i] == i);
        assert(f.ensures((bs[i], items[i]), bs[i + 1]));
    }
    lemma_binent_steps(p, n, bs, (n + 1) as nat);
}


impl Distribution<f64> for Binomial {
    /// Returns the mean of the binomial distribution
    ///
    /// # Formula
    ///
    /// ```text
    /// p * n
    /// ```
    fn mean(&self) -> Option<f64> {
        Some(self.p * self.n as f64)
    }

    /// Returns the variance of the binomial distribution
    ///
    /// # Formula
    ///
    /// ```text
    /// n * p * (1 - p)
    /// ```
    fn variance(&self) -> Option<f64> {
        Some(self.p * (1.0 - self.p) * self.n as f64)
    }

    /// Returns the entropy of the binomial distribution
    ///
    /// # Formula
    ///
    /// ```text
    /// (1 / 2) * ln (2 * π * e * n * p * (1 - p))
    /// ```
    fn entropy(&self) -> (r: Option<f64>)
        requires
            vopt_field_Binomial_n(*self) < u64::MAX || binent_degenerate(vopt_field_Binomial_p(*self)),
        ensures
            exists|s: f64| #[trigger] binent_wit(s) && same(s, if binent_degenerate(vopt_field_Binomial_p(*self)) { 0.0f64 } else { binent_fold(vopt_field_Binomial_p(*self), vopt_field_Binomial_n(*self), (vopt_field_Binomial_n(*self) + 1) as nat) }) && r == Some(s),
    {
        let entr = if self.p == 0.0 || self.p == 1.0 {
            0.0
        } else {
            (0..self.n + 1).fold(0.0, |acc: f64, x: u64| -> (r: f64)
                requires
                    x <= self.n,
                ensures
                    binent_step(self.p, self.n, acc, x as int, r),
            {
                let p = self.pmf(x);
                if p == 0.0 { acc } else { acc - p * p.ln() }
            })
        };
        proof {
            if !binent_degenerate(self.p) {
                broadcast use lemma_binent_fold_post;
                assert(same(entr, binent_fold(self.p, self.n, (self.n + 1) as nat)));
            }
            assert(binent_wit(entr));
        }
        Some(entr)
    }

    /// Returns the skewness of the binomial distribution
    ///
    /// # Formula
    ///
    /// ```text
    /// (1 - 2p) / sqrt(n * p * (1 - p)))
    /// ```
    fn skewness(&self) -> Option<f64> {
        Some((1.0 - 2.0 * self.p) / (self.n as f64 * self.p * (1.0 - self.p)).sqrt())
    }
}

} // verus!

impl Median<f64> for Binomial {
    /// Returns the median of the binomial distribution
    ///
    /// # Formula
    ///
    /// ```text
    /// floor(n * p)
    /// ```
    fn median(&self) -> f64 {
        (self.p * self.n as f64).floor()
    }
}

impl Mode<Option<u64>> for Binomial {
    /// Returns the mode for the binomial distribution
    ///
    /// # Formula
    ///
    /// ```text
    /// floor((n + 1) * p)
    /// ```
    fn mode(&self) -> Option<u64> {
        let mode = if self.p == 0.0 {
            0
        } else if self.p == 1.0 {
            self.n
        } else {
            ((self.n as f64 + 1.0) * self.p).floor() as u64
        };
        Some(mode)
    }
}

verus! {

impl Discrete<u64, f64> for Binomial {
    /// Calculates the probability mass function for the binomial
    /// distribution at `x`
    ///
    /// # Formula
    ///
    /// ```text
    /// (n choose k) * p^k * (1 - p)^(n - k)
    /// ```
    fn pmf(&self, x: u64) -> (r: f64)
        ensures
            x <= vopt_field_Binomial_n(*self) && !binent_degenerate(vopt_field_Binomial_p(*self))
                ==> canon(r) == binent_pmf(vopt_field_Binomial_p(*self), vopt_field_Binomial_n(*self), x as int),
    {
        if x > self.n {
            0.0
        } else if self.p == 0.0 {
            if x == 0 { 1.0 } else { 0.0 }
        } else if self.p == 1.0 {
            if x == self.n { 1.0 } else { 0.0 }
        } else {
            (factorial::ln_binomial(self.n, x)
                + x as f64 * self.p.ln()
                + (self.n - x) as f64 * (1.0 - self.p).ln())
            .exp()
        }
    }

    /// Calculates the log probability mass function for the binomial
    /// distribution at `x`
    ///
    /// # Formula
    ///
    /// ```text
    /// ln((n choose k) * p^k * (1 - p)^(n - k))
    /// ```
    fn ln_pmf(&self, x: u64) -> f64 {
        if x > self.n {
            f64::NEG_INFINITY
        } else if self.p == 0.0 {
            if x == 0 { 0.0 } else { f64::NEG_INFINITY }
        } else if self.p == 1.0 {
            if x == self.n { 0.0 } else { f64::NEG_INFINITY }
        } else {
            factorial::ln_binomial(self.n, x)
                + x as f64 * self.p.ln()
                + (self.n - x) as f64 * (1.0 - self.p).ln()
        }
    }
}

} // verus!

#[rustfmt::skip]
#[cfg(test)]
mod tests {
    use super::*;
    use crate::distribution::internal::density_util;
    use crate::prec;
    crate::distribution::internal::testing_boiler!(p: f64, n: u64; Binomial; BinomialError);

    #[test]
    fn test_create() {
        create_ok(0.0, 4);
        create_ok(0.3, 3);
        create_ok(1.0, 2);
    }

    #[test]
    fn test_bad_create() {
        create_err(f64::NAN, 1);
        create_err(-1.0, 1);
        create_err(2.0, 1);
    }

    #[test]
    fn test_mean() {
        let mean = |x: Binomial| x.mean().unwrap();
        test_exact(0.0, 4, 0.0, mean);
        test_absolute(0.3, 3, 0.9, 1e-15, mean);
        test_exact(1.0, 2, 2.0, mean);
    }

    #[test]
    fn test_variance() {
        let variance = |x: Binomial| x.variance().unwrap();
        test_exact(0.0, 4, 0.0, variance);
        test_exact(0.3, 3, 0.63, variance);
        test_exact(1.0, 2, 0.0, variance);
    }

    #[test]
    fn test_entropy() {
        let entropy = |x: Binomial| x.entropy().unwrap();
        test_exact(0.0, 4, 0.0, entropy);
        test_absolute(0.3, 3, 1.1404671643037712668976423399228972051669206536461, 1e-15, entropy);
        test_exact(1.0, 2, 0.0, entropy);
    }

    #[test]
    fn test_skewness() {
        let skewness = |x: Binomial| x.skewness().unwrap();
        test_exact(0.0, 4, f64::INFINITY, skewness);
        test_exact(0.3, 3, 0.503952630678969636286, skewness);
        test_exact(1.0, 2, f64::NEG_INFINITY, skewness);
    }

    #[test]
    fn test_median() {
        let median = |x: Binomial| x.median();
        test_exact(0.0, 4, 0.0, median);
        test_exact(0.3, 3, 0.0, median);
        test_exact(1.0, 2, 2.0, median);
    }

    #[test]
    fn test_mode() {
        let mode = |x: Binomial| x.mode().unwrap();
        test_exact(0.0, 4, 0, mode);
        test_exact(0.3, 3, 1, mode);
        test_exact(1.0, 2, 2, mode);
    }

    #[test]
    fn test_min_max() {
        let min = |x: Binomial| x.min();
        let max = |x: Binomial| x.max();
        test_exact(0.3, 10, 0, min);
        test_exact(0.3, 10, 10, max);
    }

    #[test]
    fn test_pmf() {
        let pmf = |arg: u64| move |x: Binomial| x.pmf(arg);
        test_exact(0.0, 1, 1.0, pmf(0));
        test_exact(0.0, 1, 0.0, pmf(1));
        test_exact(0.0, 3, 1.0, pmf(0));
        test_exact(0.0, 3, 0.0, pmf(1));
        test_exact(0.0, 3, 0.0, pmf(3));
        test_exact(0.0, 10, 1.0, pmf(0));
        test_exact(0.0, 10, 0.0, pmf(1));
        test_exact(0.0, 10, 0.0, pmf(10));
        test_exact(0.3, 1, 0.69999999999999995559107901499373838305473327636719, pmf(0));
        test_exact(0.3, 1, 0.2999999999999999888977697537484345957636833190918, pmf(1));
        test_exact(0.3, 3, 0.34299999999999993471888615204079956461021032657166, pmf(0));
        test_absolute(0.3, 3, 0.44099999999999992772448109690231306411849135972008, 1e-15, pmf(1));
        test_absolute(0.3, 3, 0.026999999999999997002397833512077451789759292859569, 1e-16, pmf(3));
        test_absolute(0.3, 10, 0.02824752489999998207939855277004937778546385011091, 1e-17, pmf(0));
        test_absolute(0.3, 10, 0.12106082099999992639752977030555903089040470780077, 1e-15, pmf(1));
        test_absolute(0.3, 10, 0.0000059048999999999978147480206303047454017251032868501, 1e-20, pmf(10));
        test_exact(1.0, 1, 0.0, pmf(0));
        test_exact(1.0, 1, 1.0, pmf(1));
        test_exact(1.0, 3, 0.0, pmf(0));
        test_exact(1.0, 3, 0.0, pmf(1));
        test_exact(1.0, 3, 1.0, pmf(3));
        test_exact(1.0, 10, 0.0, pmf(0));
        test_exact(1.0, 10, 0.0, pmf(1));
        test_exact(1.0, 10, 1.0, pmf(10));
    }

    #[test]
    fn test_ln_pmf() {
        let ln_pmf = |arg: u64| move |x: Binomial| x.ln_pmf(arg);
        test_exact(0.0, 1, 0.0, ln_pmf(0));
        test_exact(0.0, 1, f64::NEG_INFINITY, ln_pmf(1));
        test_exact(0.0, 3, 0.0, ln_pmf(0));
        test_exact(0.0, 3, f64::NEG_INFINITY, ln_pmf(1));
        test_exact(0.0, 3, f64::NEG_INFINITY, ln_pmf(3));
        test_exact(0.0, 10, 0.0, ln_pmf(0));
        test_exact(0.0, 10, f64::NEG_INFINITY, ln_pmf(1));
        test_exact(0.0, 10, f64::NEG_INFINITY, ln_pmf(10));
        test_exact(0.3, 1, -0.3566749439387324423539544041072745145718090708995, ln_pmf(0));
        test_exact(0.3, 1, -1.2039728043259360296301803719337238685164245381839, ln_pmf(1));
        test_exact(0.3, 3, -1.0700248318161973270618632123218235437154272126985, ln_pmf(0));
        test_absolute(0.3, 3, -0.81871040353529122294284394322574719301255212216016, 1e-15, ln_pmf(1));
        test_absolute(0.3, 3, -3.6119184129778080888905411158011716055492736145517, 1e-15, ln_pmf(3));
        test_exact(0.3, 10, -3.566749439387324423539544041072745145718090708995, ln_pmf(0));
        test_absolute(0.3, 10, -2.1114622067804823267977785542148302920616046876506, 1e-14, ln_pmf(1));
        test_exact(0.3, 10, -12.039728043259360296301803719337238685164245381839, ln_pmf(10));
        test_exact(1.0, 1, f64::NEG_INFINITY, ln_pmf(0));
        test_exact(1.0, 1, 0.0, ln_pmf(1));
        test_exact(1.0, 3, f64::NEG_INFINITY, ln_pmf(0));
        test_exact(1.0, 3, f64::NEG_INFINITY, ln_pmf(1));
        test_exact(1.0, 3, 0.0, ln_pmf(3));
        test_exact(1.0, 10, f64::NEG_INFINITY, ln_pmf(0));
        test_exact(1.0, 10, f64::NEG_INFINITY, ln_pmf(1));
        test_exact(1.0, 10, 0.0, ln_pmf(10));
    }

    #[test]
    fn test_probability_near_one_is_not_degenerate() {
        let p = 1.0 - 5e-10;
        let n = 10;
        let dist = create_ok(p, n);
        let expected = n as f64 * p.powi(n as i32 - 1) * (1.0 - p);
        prec::assert_relative_eq!(dist.pmf(n - 1), expected);
        prec::assert_relative_eq!(dist.ln_pmf(n - 1), expected.ln());
        assert!(dist.entropy().unwrap() > 0.0);

        let large_dist = create_ok(p, 1000);
        assert!(large_dist.entropy().unwrap().is_finite());
    }

    #[test]
    fn test_cdf() {
        let cdf = |arg: u64| move |x: Binomial| x.cdf(arg);
        test_exact(0.0, 1, 1.0, cdf(0));
        test_exact(0.0, 1, 1.0, cdf(1));
        test_exact(0.0, 3, 1.0, cdf(0));
        test_exact(0.0, 3, 1.0, cdf(1));
        test_exact(0.0, 3, 1.0, cdf(3));
        test_exact(0.0, 10, 1.0, cdf(0));
        test_exact(0.0, 10, 1.0, cdf(1));
        test_exact(0.0, 10, 1.0, cdf(10));
        test_absolute(0.3, 1, 0.7, 1e-15, cdf(0));
        test_exact(0.3, 1, 1.0, cdf(1));
        test_absolute(0.3, 3, 0.343, 1e-14, cdf(0));
        test_absolute(0.3, 3, 0.784, 1e-15, cdf(1));
        test_exact(0.3, 3, 1.0, cdf(3));
        test_absolute(0.3, 10, 0.0282475249, 1e-16, cdf(0));
        test_absolute(0.3, 10, 0.1493083459, 1e-14, cdf(1));
        test_exact(0.3, 10, 1.0, cdf(10));
        test_exact(1.0, 1, 0.0, cdf(0));
        test_exact(1.0, 1, 1.0, cdf(1));
        test_exact(1.0, 3, 0.0, cdf(0));
        test_exact(1.0, 3, 0.0, cdf(1));
        test_exact(1.0, 3, 1.0, cdf(3));
        test_exact(1.0, 10, 0.0, cdf(0));
        test_exact(1.0, 10, 0.0, cdf(1));
        test_exact(1.0, 10, 1.0, cdf(10));
    }

    #[test]
    fn test_sf() {
        let sf = |arg: u64| move |x: Binomial| x.sf(arg);
        test_exact(0.0, 1, 0.0, sf(0));
        test_exact(0.0, 1, 0.0, sf(1));
        test_exact(0.0, 3, 0.0, sf(0));
        test_exact(0.0, 3, 0.0, sf(1));
        test_exact(0.0, 3, 0.0, sf(3));
        test_exact(0.0, 10, 0.0, sf(0));
        test_exact(0.0, 10, 0.0, sf(1));
        test_exact(0.0, 10, 0.0, sf(10));
        test_absolute(0.3, 1, 0.3, 1e-15, sf(0));
        test_exact(0.3, 1, 0.0, sf(1));
        test_absolute(0.3, 3, 0.657, 1e-14, sf(0));
        test_absolute(0.3, 3, 0.216, 1e-15, sf(1));
        test_exact(0.3, 3, 0.0, sf(3));
        test_absolute(0.3, 10, 0.9717524751000001, 1e-16, sf(0));
        test_absolute(0.3, 10, 0.850691654100002, 1e-14, sf(1));
        test_exact(0.3, 10, 0.0, sf(10));
        test_exact(1.0, 1, 1.0, sf(0));
        test_exact(1.0, 1, 0.0, sf(1));
        test_exact(1.0, 3, 1.0, sf(0));
        test_exact(1.0, 3, 1.0, sf(1));
        test_exact(1.0, 3, 0.0, sf(3));
        test_exact(1.0, 10, 1.0, sf(0));
        test_exact(1.0, 10, 1.0, sf(1));
        test_exact(1.0, 10, 0.0, sf(10));
    }

    #[test]
    fn test_cdf_upper_bound() {
        let cdf = |arg: u64| move |x: Binomial| x.cdf(arg);
        test_exact(0.5, 3, 1.0, cdf(5));
    }

    #[test]
    fn test_sf_upper_bound() {
        let sf = |arg: u64| move |x: Binomial| x.sf(arg);
        test_exact(0.5, 3, 0.0, sf(5));
    }

    #[test]
    fn test_inverse_cdf() {
        let invcdf = |arg: f64| move |x: Binomial| x.inverse_cdf(arg);
        test_exact(0.4, 5, 2, invcdf(0.3456));

        // cases in issue #185
        test_exact(0.018, 465, 1, invcdf(3.472e-4));
        test_exact(0.5, 6, 4, invcdf(0.75));

        // case in issue #330
        test_exact(0.05, 2, 0, invcdf(0.5));      
        test_exact(0.005, 10, 0, invcdf(0.9));      
    }

    #[test]
    fn test_cdf_inverse_cdf() {
        let cdf_invcdf = |arg: u64| move |x: Binomial| x.inverse_cdf(x.cdf(arg));
        test_exact(0.3, 10, 3, cdf_invcdf(3));
        test_exact(0.3, 10, 4, cdf_invcdf(4));
        test_exact(0.5, 6, 4, cdf_invcdf(4));
    }

    #[test]
    fn test_discrete() {
        density_util::check_discrete_distribution(&create_ok(0.3, 5), 5);
        density_util::check_discrete_distribution(&create_ok(0.7, 10), 10);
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
    /// One call of `Binomial::new(p, n).entropy()`.
    #[derive(Clone, Debug)]
    pub struct VoptIn {
        p: f64,
        n: u64,
    }
    type VoptOut = Option<f64>;

    fn vopt_pre(x: &VoptIn) -> bool {
        // `n + 1` must not overflow on the summing path (the original overflows there too).
        (0.0..=1.0).contains(&x.p) && (x.p == 0.0 || x.p == 1.0 || x.n < u64::MAX)
    }

    fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn {
        let unit = (rng.next_u64() >> 11) as f64 / (1u64 << 53) as f64;
        if realistic {
            // Trial counts from a handful to a few thousand, evenly over the size classes.
            let n = match rng.below(4) {
                0 => 1 + rng.below(30),
                1 => 30 + rng.below(141),
                2 => 171 + rng.below(830),
                _ => 1000 + rng.below(3000),
            };
            return VoptIn { p: 0.01 + 0.98 * unit, n };
        }
        let p = match rng.below(10) {
            0 => 0.0,
            1 => 1.0,
            2 => 0.5,
            3 => f64::from_bits(1),
            4 => f64::MIN_POSITIVE,
            5 => 1.0 - f64::EPSILON / 2.0,
            6 => unit * 1e-12,
            7 => 1.0 - unit * 1e-9,
            _ => unit,
        };
        let n = if p == 0.0 || p == 1.0 {
            rng.edgy_u64()
        } else {
            match rng.below(64) {
                0 => 8190 + rng.below(5),
                1 => 8192 + rng.below(12_000),
                2..=9 => 1022 + rng.below(5),
                10..=25 => 168 + rng.below(6),
                26..=35 => 339 + rng.below(6),
                36..=45 => rng.below(4),
                _ => rng.below(400),
            }
        };
        VoptIn { p, n }
    }

    fn vopt_run(x: &mut VoptIn) -> VoptOut {
        Binomial::new(x.p, x.n).unwrap().entropy()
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
