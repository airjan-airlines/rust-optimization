use crate::distribution::{Discrete, DiscreteCDF};
use crate::function::factorial;
use crate::statistics::*;
use core::cmp;
#[allow(unused_imports)]
use crate::vopt_ieee64::*;
#[allow(unused_imports)]
use vstd::prelude::*;
#[cfg(not(feature = "std"))]
use num_traits::Float as _;

verus! {

pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;

/// The distribution's parameters (private fields): population N, successes K, draws n.
pub closed spec fn vopt_hg_pop(d: Hypergeometric) -> int { d.population as int }
pub closed spec fn vopt_hg_succ(d: Hypergeometric) -> int { d.successes as int }
pub closed spec fn vopt_hg_draws(d: Hypergeometric) -> int { d.draws as int }

/// `f64::NEG_INFINITY`.
pub open spec fn vopt_hg_neg_inf() -> f64 { choose|f: f64| isinf(f) && neg(f) }

/// `ln(n!)` exactly as the crate's `ln_factorial` returns it.
pub open spec fn vopt_hg_ln_fact(n: int) -> f64 { canon(vopt_box_ln_factorial(n as u64)) }

/// `ln_binomial(n, k)`, bit for bit.
pub open spec fn vopt_hg_ln_binom(n: int, k: int) -> f64 {
    if k > n { vopt_hg_neg_inf() } else { fsub(fsub(vopt_hg_ln_fact(n), vopt_hg_ln_fact(k)), vopt_hg_ln_fact(n - k)) }
}

/// The i-th term of the CDF sum: exp(ln C(succ, i) + ln C(pop - succ, draws - i) - ln C(pop, draws)).
pub open spec fn vopt_hg_term(pop: int, succ: int, draws: int, i: int) -> f64 {
    fexp(fsub(fadd(vopt_hg_ln_binom(succ, i), vopt_hg_ln_binom(pop - succ, draws - i)), vopt_hg_ln_binom(pop, draws)))
}

/// Terms 0..m added left to right, starting from +0.0.
pub open spec fn vopt_hg_sum(pop: int, succ: int, draws: int, m: nat) -> f64
    decreases m
{
    if m == 0 { 0.0f64 } else { fadd(vopt_hg_sum(pop, succ, draws, (m - 1) as nat), vopt_hg_term(pop, succ, draws, m - 1)) }
}

/// The value of `cdf(x)`: 0 below the support, 1 from its maximum on, the sum of terms 0..=x between.
pub open spec fn vopt_hg_cdf(pop: int, succ: int, draws: int, x: int) -> f64 {
    if x < draws + succ - pop { 0.0f64 }
    else if x >= succ || x >= draws { 1.0f64 }
    else { vopt_hg_sum(pop, succ, draws, (x + 1) as nat) }
}

/// `f64::NEG_INFINITY` is the only negative infinity.
pub proof fn lemma_hg_neg_inf()
    ensures
        forall|f: f64| #[trigger] vstd::float::FloatBitsProperties::to_bits_spec(&f) == 0xfff0_0000_0000_0000u64 ==> f == vopt_hg_neg_inf(),
{
    assert forall|f: f64| #[trigger] vstd::float::FloatBitsProperties::to_bits_spec(&f) == 0xfff0_0000_0000_0000u64 implies f == vopt_hg_neg_inf() by {
        assert(isinf(f) && neg(f));
        let c = vopt_hg_neg_inf();
        assert(isinf(c) && neg(c));
        lemma_same_by(f, c);
    }
}

/// A chain of partial sums that adds term `j` at step `j` computes `vopt_hg_sum`.
proof fn lemma_hg_chain(pop: int, succ: int, draws: int, bs: Seq<f64>, m: nat)
    requires
        m < bs.len(),
        bs[0] == 0.0f64,
        forall|j: int| 0 <= j < bs.len() - 1 ==> same(#[trigger] bs[j + 1], fadd(bs[j], vopt_hg_term(pop, succ, draws, j))),
    ensures
        same(bs[m as int], vopt_hg_sum(pop, succ, draws, m)),
    decreases m,
{
    broadcast use group_ieee64;
    if m > 0 {
        lemma_hg_chain(pop, succ, draws, bs, (m - 1) as nat);
        let j = m - 1;
        assert(same(bs[j + 1], fadd(bs[j], vopt_hg_term(pop, succ, draws, j))));
    }
}

/// Implements the
/// [Hypergeometric](http://en.wikipedia.org/wiki/Hypergeometric_distribution)
/// distribution
///
/// # Examples
///
/// ```
/// use statrs::distribution::{Hypergeometric, Discrete};
/// use statrs::statistics::Distribution;
/// use approx::assert_abs_diff_eq;
///
/// let n = Hypergeometric::new(500, 50, 100).unwrap();
/// assert_eq!(n.mean().unwrap(), 10.);
/// assert_abs_diff_eq!(n.pmf(10), 0.14736784, epsilon = 1e-8);
/// assert_abs_diff_eq!(n.pmf(25), 3.537e-7, epsilon = 1e-10);
/// ```
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Hypergeometric {
    population: u64,
    successes: u64,
    draws: u64,
}

} // verus!

/// Represents the errors that can occur when creating a [`Hypergeometric`].
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[non_exhaustive]
pub enum HypergeometricError {
    /// The number of successes is greater than the population.
    TooManySuccesses,

    /// The number of draws is greater than the population.
    TooManyDraws,
}

impl core::fmt::Display for HypergeometricError {
    #[cfg_attr(coverage_nightly, coverage(off))]
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        match self {
            HypergeometricError::TooManySuccesses => write!(f, "successes > population"),
            HypergeometricError::TooManyDraws => write!(f, "draws > population"),
        }
    }
}

impl core::error::Error for HypergeometricError {}

impl Hypergeometric {
    /// Constructs a new hypergeometric distribution
    /// with a population (N) of `population`, number
    /// of successes (K) of `successes`, and number of draws
    /// (n) of `draws`.
    ///
    /// # Errors
    ///
    /// If `successes > population` or `draws > population`.
    ///
    /// # Examples
    ///
    /// ```
    /// use statrs::distribution::Hypergeometric;
    ///
    /// let mut result = Hypergeometric::new(2, 2, 2);
    /// assert!(result.is_ok());
    ///
    /// result = Hypergeometric::new(2, 3, 2);
    /// assert!(result.is_err());
    /// ```
    pub fn new(
        population: u64,
        successes: u64,
        draws: u64,
    ) -> Result<Hypergeometric, HypergeometricError> {
        if successes > population {
            return Err(HypergeometricError::TooManySuccesses);
        }

        if draws > population {
            return Err(HypergeometricError::TooManyDraws);
        }

        Ok(Hypergeometric {
            population,
            successes,
            draws,
        })
    }

    /// Returns the population size of the hypergeometric
    /// distribution
    ///
    /// # Examples
    ///
    /// ```
    /// use statrs::distribution::Hypergeometric;
    ///
    /// let n = Hypergeometric::new(10, 5, 3).unwrap();
    /// assert_eq!(n.population(), 10);
    /// ```
    pub fn population(&self) -> u64 {
        self.population
    }

    /// Returns the number of observed successes of the hypergeometric
    /// distribution
    ///
    /// # Examples
    ///
    /// ```
    /// use statrs::distribution::Hypergeometric;
    ///
    /// let n = Hypergeometric::new(10, 5, 3).unwrap();
    /// assert_eq!(n.successes(), 5);
    /// ```
    pub fn successes(&self) -> u64 {
        self.successes
    }

    /// Returns the number of draws of the hypergeometric
    /// distribution
    ///
    /// # Examples
    ///
    /// ```
    /// use statrs::distribution::Hypergeometric;
    ///
    /// let n = Hypergeometric::new(10, 5, 3).unwrap();
    /// assert_eq!(n.draws(), 3);
    /// ```
    pub fn draws(&self) -> u64 {
        self.draws
    }

    /// Returns population, successes, and draws in that order
    /// as a tuple of doubles
    fn values_f64(&self) -> (f64, f64, f64) {
        (
            self.population as f64,
            self.successes as f64,
            self.draws as f64,
        )
    }
}

impl core::fmt::Display for Hypergeometric {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "Hypergeometric({},{},{})",
            self.population, self.successes, self.draws
        )
    }
}

#[cfg(feature = "rand")]
#[cfg_attr(docsrs, doc(cfg(feature = "rand")))]
impl ::rand::distr::Distribution<u64> for Hypergeometric {
    fn sample<R: ::rand::Rng + ?Sized>(&self, rng: &mut R) -> u64 {
        let mut population = self.population as f64;
        let mut successes = self.successes as f64;
        let mut draws = self.draws;
        let mut x = 0;
        loop {
            let p = successes / population;
            let next: f64 = ::rand::RngExt::random(rng);
            if next < p {
                x += 1;
                successes -= 1.0;
            }
            population -= 1.0;
            draws -= 1;
            if draws == 0 {
                break;
            }
        }
        x
    }
}

#[cfg(feature = "rand")]
#[cfg_attr(docsrs, doc(cfg(feature = "rand")))]
impl ::rand::distr::Distribution<f64> for Hypergeometric {
    fn sample<R: ::rand::Rng + ?Sized>(&self, rng: &mut R) -> f64 {
        ::rand::RngExt::sample::<u64, _>(rng, self) as f64
    }
}

verus! {

impl DiscreteCDF<u64, f64> for Hypergeometric {
    /// Calculates the cumulative distribution function for the hypergeometric
    /// distribution at `x`
    ///
    /// # Formula
    ///
    /// ```text
    /// 1 - ((n choose x+1) * (N-n choose K-x-1)) / (N choose K) * 3_F_2(1,
    /// x+1-K, x+1-n; k+2, N+x+2-K-n; 1)
    /// ```
    ///
    /// where `N` is population, `K` is successes, `n` is draws,
    /// and `p_F_q` is the
    /// [generalized hypergeometric function](https://en.wikipedia.org/wiki/Generalized_hypergeometric_function)
    ///
    /// Calculated as a discrete integral over the probability mass
    /// function evaluated from 0..x+1
    fn cdf(&self, x: u64) -> (r: f64)
        requires
            vopt_hg_succ(*self) <= vopt_hg_pop(*self),
            vopt_hg_draws(*self) <= vopt_hg_pop(*self),
            vopt_hg_draws(*self) + vopt_hg_succ(*self) <= u64::MAX,
        ensures
            same(r, vopt_hg_cdf(vopt_hg_pop(*self), vopt_hg_succ(*self), vopt_hg_draws(*self), x as int)),
    {
        broadcast use group_ieee64;
        broadcast use vstd::std_specs::range::group_range_axioms;
        if x < self.min() {
            0.0
        } else if x >= self.max() {
            1.0
        } else {
            let k = x;
            let ln_denom = factorial::ln_binomial(self.population, self.draws);
            proof {
                let (pop, succ, draws) = (vopt_hg_pop(*self), vopt_hg_succ(*self), vopt_hg_draws(*self));
                let items = vstd::std_specs::iter::IteratorSpec::remaining(&(0u64..(k + 1) as u64));
                assert(items.len() == k + 1);
                assert(forall|j: int| 0 <= j < items.len() ==> #[trigger] items[j] == j);
                assert forall|bs: Seq<f64>|
                    bs.len() == k + 2 && bs[0] == 0.0f64 && (forall|j: int| 0 <= j < k + 1 ==>
                        #[trigger] items[j] == j && same(bs[j + 1], fadd(bs[j], vopt_hg_term(pop, succ, draws, j))))
                    implies same(#[trigger] bs.last(), vopt_hg_sum(pop, succ, draws, (k + 1) as nat)) by {
                    assert forall|j: int| 0 <= j < bs.len() - 1 implies
                        same(#[trigger] bs[j + 1], fadd(bs[j], vopt_hg_term(pop, succ, draws, j))) by {
                        assert(items[j] == j);
                    }
                    lemma_hg_chain(pop, succ, draws, bs, (k + 1) as nat);
                }
            }
            (0..k + 1).fold(0.0, |acc: f64, i: u64| -> (t: f64)
                requires
                    i <= k,
                ensures
                    same(t, fadd(acc, vopt_hg_term(vopt_hg_pop(*self), vopt_hg_succ(*self), vopt_hg_draws(*self), i as int))),
            {
                acc + (factorial::ln_binomial(self.successes, i)
                    + factorial::ln_binomial(self.population - self.successes, self.draws - i)
                    - ln_denom)
                    .exp()
            })
        }
    }

    /// Calculates the survival function for the hypergeometric
    /// distribution at `x`
    ///
    /// # Formula
    ///
    /// ```text
    /// 1 - ((n choose x+1) * (N-n choose K-x-1)) / (N choose K) * 3_F_2(1,
    /// x+1-K, x+1-n; x+2, N+x+2-K-n; 1)
    /// ```
    ///
    /// where `N` is population, `K` is successes, `n` is draws,
    /// and `p_F_q` is the
    /// [generalized hypergeometric function](https://en.wikipedia.org/wiki/Generalized_hypergeometric_function)
    ///
    /// Calculated as a discrete integral over the probability mass
    /// function evaluated from (x+1)..max
    fn sf(&self, x: u64) -> (r: f64)
        requires
            vopt_hg_succ(*self) <= vopt_hg_pop(*self),
            vopt_hg_draws(*self) <= vopt_hg_pop(*self),
            vopt_hg_draws(*self) + vopt_hg_succ(*self) <= u64::MAX,
    {
        broadcast use group_ieee64;
        broadcast use vstd::std_specs::range::group_range_axioms;
        if x < self.min() {
            1.0
        } else if x >= self.max() {
            0.0
        } else {
            let k = x;
            let ln_denom = factorial::ln_binomial(self.population, self.draws);
            (k + 1..=self.max()).fold(0.0, |acc: f64, i: u64| -> (t: f64)
                requires
                    i <= vopt_hg_draws(*self),
            {
                acc + (factorial::ln_binomial(self.successes, i)
                    + factorial::ln_binomial(self.population - self.successes, self.draws - i)
                    - ln_denom)
                    .exp()
            })
        }
    }
}

impl Min<u64> for Hypergeometric {
    /// Returns the minimum value in the domain of the
    /// hypergeometric distribution representable by a 64-bit
    /// integer
    ///
    /// # Formula
    ///
    /// ```text
    /// max(0, n + K - N)
    /// ```
    ///
    /// where `N` is population, `K` is successes, and `n` is draws
    fn min(&self) -> (r: u64)
        requires
            vopt_hg_draws(*self) + vopt_hg_succ(*self) <= u64::MAX,
        ensures
            r == if vopt_hg_draws(*self) + vopt_hg_succ(*self) >= vopt_hg_pop(*self) {
                vopt_hg_draws(*self) + vopt_hg_succ(*self) - vopt_hg_pop(*self)
            } else {
                0
            },
    {
        (self.draws + self.successes).saturating_sub(self.population)
    }
}

impl Max<u64> for Hypergeometric {
    /// Returns the maximum value in the domain of the
    /// hypergeometric distribution representable by a 64-bit
    /// integer
    ///
    /// # Formula
    ///
    /// ```text
    /// min(K, n)
    /// ```
    ///
    /// where `K` is successes and `n` is draws
    fn max(&self) -> (r: u64)
        ensures
            r == if vopt_hg_succ(*self) <= vopt_hg_draws(*self) { vopt_hg_succ(*self) } else { vopt_hg_draws(*self) },
    {
        cmp::min(self.successes, self.draws)
    }
}

} // verus!

impl Distribution<f64> for Hypergeometric {
    /// Returns the mean of the hypergeometric distribution
    ///
    /// # None
    ///
    /// If `N` is `0`
    ///
    /// # Formula
    ///
    /// ```text
    /// K * n / N
    /// ```
    ///
    /// where `N` is population, `K` is successes, and `n` is draws
    fn mean(&self) -> Option<f64> {
        if self.population == 0 {
            None
        } else {
            Some(self.successes as f64 * self.draws as f64 / self.population as f64)
        }
    }

    /// Returns the variance of the hypergeometric distribution
    ///
    /// # None
    ///
    /// If `N <= 1`
    ///
    /// # Formula
    ///
    /// ```text
    /// n * (K / N) * ((N - K) / N) * ((N - n) / (N - 1))
    /// ```
    ///
    /// where `N` is population, `K` is successes, and `n` is draws
    fn variance(&self) -> Option<f64> {
        if self.population <= 1 {
            None
        } else {
            let (population, successes, draws) = self.values_f64();
            let val = draws * successes * (population - draws) * (population - successes)
                / (population * population * (population - 1.0));
            Some(val)
        }
    }

    /// Returns the skewness of the hypergeometric distribution
    ///
    /// # None
    ///
    /// If `N <= 2`
    ///
    /// # Formula
    ///
    /// ```text
    /// ((N - 2K) * (N - 1)^(1 / 2) * (N - 2n)) / ([n * K * (N - K) * (N -
    /// n)]^(1 / 2) * (N - 2))
    /// ```
    ///
    /// where `N` is population, `K` is successes, and `n` is draws
    fn skewness(&self) -> Option<f64> {
        if self.population <= 2 {
            None
        } else {
            let (population, successes, draws) = self.values_f64();
            let val = (population - 1.0).sqrt()
                * (population - 2.0 * draws)
                * (population - 2.0 * successes)
                / ((draws * successes * (population - successes) * (population - draws)).sqrt()
                    * (population - 2.0));
            Some(val)
        }
    }
}

impl Mode<Option<u64>> for Hypergeometric {
    /// Returns the mode of the hypergeometric distribution
    ///
    /// # Formula
    ///
    /// ```text
    /// floor((n + 1) * (k + 1) / (N + 2))
    /// ```
    ///
    /// where `N` is population, `K` is successes, and `n` is draws
    fn mode(&self) -> Option<u64> {
        Some(((self.draws + 1) * (self.successes + 1)) / (self.population + 2))
    }
}

impl Discrete<u64, f64> for Hypergeometric {
    /// Calculates the probability mass function for the hypergeometric
    /// distribution at `x`
    ///
    /// # Formula
    ///
    /// ```text
    /// (K choose x) * (N-K choose n-x) / (N choose n)
    /// ```
    ///
    /// where `N` is population, `K` is successes, and `n` is draws
    fn pmf(&self, x: u64) -> f64 {
        if x > self.draws {
            0.0
        } else {
            factorial::binomial(self.successes, x)
                * factorial::binomial(self.population - self.successes, self.draws - x)
                / factorial::binomial(self.population, self.draws)
        }
    }

    /// Calculates the log probability mass function for the hypergeometric
    /// distribution at `x`
    ///
    /// # Formula
    ///
    /// ```text
    /// ln((K choose x) * (N-K choose n-x) / (N choose n))
    /// ```
    ///
    /// where `N` is population, `K` is successes, and `n` is draws
    fn ln_pmf(&self, x: u64) -> f64 {
        factorial::ln_binomial(self.successes, x)
            + factorial::ln_binomial(self.population - self.successes, self.draws - x)
            - factorial::ln_binomial(self.population, self.draws)
    }
}

#[rustfmt::skip]
#[cfg(test)]
mod tests {
    use super::*;
    use crate::distribution::internal::density_util;
    use crate::distribution::internal::testing_boiler;
    use core::f64::consts as f64_consts;

    testing_boiler!(population: u64, successes: u64, draws: u64; Hypergeometric; HypergeometricError);

    #[test]
    fn test_create() {
        create_ok(0, 0, 0);
        create_ok(1, 1, 1,);
        create_ok(2, 1, 1);
        create_ok(2, 2, 2);
        create_ok(10, 1, 1);
        create_ok(10, 5, 3);
    }

    #[test]
    fn test_bad_create() {
        test_create_err(2, 3, 2, HypergeometricError::TooManySuccesses);
        test_create_err(10, 5, 20, HypergeometricError::TooManyDraws);
        create_err(0, 1, 1);
    }

    #[test]
    fn test_mean() {
        let mean = |x: Hypergeometric| x.mean().unwrap();
        test_exact(1, 1, 1, 1.0, mean);
        test_exact(2, 1, 1, 0.5, mean);
        test_exact(2, 2, 2, 2.0, mean);
        test_exact(10, 1, 1, 0.1, mean);
        test_exact(10, 5, 3, 15.0 / 10.0, mean);
    }

    #[test]
    fn test_mean_with_population_0() {
        test_none(0, 0, 0, |dist| dist.mean());
    }

    #[test]
    fn test_variance() {
        let variance = |x: Hypergeometric| x.variance().unwrap();
        test_exact(2, 1, 1, 0.25, variance);
        test_exact(2, 2, 2, 0.0, variance);
        test_exact(10, 1, 1, 81.0 / 900.0, variance);
        test_exact(10, 5, 3, 525.0 / 900.0, variance);
    }

    #[test]
    fn test_variance_with_pop_lte_1() {
        test_none(1, 1, 1, |dist| dist.variance());
    }

    #[test]
    fn test_skewness() {
        let skewness = |x: Hypergeometric| x.skewness().unwrap();
        test_exact(10, 1, 1, 8.0 / 3.0, skewness);
        test_exact(10, 5, 3, 0.0, skewness);
    }

    #[test]
    fn test_skewness_with_pop_lte_2() {
        test_none(2, 2, 2, |dist| dist.skewness());
    }

    #[test]
    fn test_mode() {
        let mode = |x: Hypergeometric| x.mode().unwrap();
        test_exact(0, 0, 0, 0, mode);
        test_exact(1, 1, 1, 1, mode);
        test_exact(2, 1, 1, 1, mode);
        test_exact(2, 2, 2, 2, mode);
        test_exact(10, 1, 1, 0, mode);
        test_exact(10, 5, 3, 2, mode);
    }

    #[test]
    fn test_min() {
        let min = |x: Hypergeometric| x.min();
        test_exact(0, 0, 0, 0, min);
        test_exact(1, 1, 1, 1, min);
        test_exact(2, 1, 1, 0, min);
        test_exact(2, 2, 2, 2, min);
        test_exact(10, 1, 1, 0, min);
        test_exact(10, 5, 3, 0, min);
    }

    #[test]
    fn test_max() {
        let max = |x: Hypergeometric| x.max();
        test_exact(0, 0, 0, 0, max);
        test_exact(1, 1, 1, 1, max);
        test_exact(2, 1, 1, 1, max);
        test_exact(2, 2, 2, 2, max);
        test_exact(10, 1, 1, 1, max);
        test_exact(10, 5, 3, 3, max);
    }

    #[test]
    fn test_pmf() {
        let pmf = |arg: u64| move |x: Hypergeometric| x.pmf(arg);
        test_exact(0, 0, 0, 1.0, pmf(0));
        test_exact(1, 1, 1, 1.0, pmf(1));
        test_exact(2, 1, 1, 0.5, pmf(0));
        test_exact(2, 1, 1, 0.5, pmf(1));
        test_exact(2, 2, 2, 1.0, pmf(2));
        test_exact(10, 1, 1, 0.9, pmf(0));
        test_exact(10, 1, 1, 0.1, pmf(1));
        test_exact(10, 5, 3, 0.41666666666666666667, pmf(1));
        test_exact(10, 5, 3, 0.083333333333333333333, pmf(3));
    }

    #[test]
    fn test_ln_pmf() {
        let ln_pmf = |arg: u64| move |x: Hypergeometric| x.ln_pmf(arg);
        test_exact(0, 0, 0, 0.0, ln_pmf(0));
        test_exact(1, 1, 1, 0.0, ln_pmf(1));
        test_exact(2, 1, 1, -f64_consts::LN_2, ln_pmf(0));
        test_exact(2, 1, 1, -f64_consts::LN_2, ln_pmf(1));
        test_exact(2, 2, 2, 0.0, ln_pmf(2));
        test_absolute(10, 1, 1, -0.1053605156578263012275, 1e-14, ln_pmf(0));
        test_absolute(10, 1, 1, -f64_consts::LN_10, 1e-14, ln_pmf(1));
        test_absolute(10, 5, 3, -0.875468737353899935621, 1e-14, ln_pmf(1));
        test_absolute(10, 5, 3, -2.484906649788000310234, 1e-14, ln_pmf(3));
    }

    #[test]
    fn test_cdf() {
        let cdf = |arg: u64| move |x: Hypergeometric| x.cdf(arg);
        test_exact(2, 1, 1, 0.5, cdf(0));
        test_absolute(10, 1, 1, 0.9, 1e-14, cdf(0));
        test_absolute(10, 5, 3, 0.5, 1e-15, cdf(1));
        test_absolute(10, 5, 3, 11.0 / 12.0, 1e-14, cdf(2));
        test_absolute(10000, 2, 9800, 199.0 / 499950.0, 1e-14, cdf(0));
        test_absolute(10000, 2, 9800, 19799.0 / 499950.0, 1e-12, cdf(1));
    }

    #[test]
    fn test_sf() {
        let sf = |arg: u64| move |x: Hypergeometric| x.sf(arg);
        test_exact(2, 1, 1, 0.5, sf(0));
        test_absolute(10, 1, 1, 0.1, 1e-14, sf(0));
        test_absolute(10, 5, 3, 0.5, 1e-15, sf(1));
        test_absolute(10, 5, 3, 1.0 / 12.0, 1e-14, sf(2));
        test_absolute(10000, 2, 9800, 499751. / 499950.0, 1e-10, sf(0));
        test_absolute(10000, 2, 9800, 480151. / 499950.0, 1e-10, sf(1));
    }

    #[test]
    fn test_cdf_arg_too_big() {
        let cdf = |arg: u64| move |x: Hypergeometric| x.cdf(arg);
        test_exact(0, 0, 0, 1.0, cdf(0));
    }

    #[test]
    fn test_cdf_arg_too_small() {
        let cdf = |arg: u64| move |x: Hypergeometric| x.cdf(arg);
        test_exact(2, 2, 2, 0.0, cdf(0));
    }

    #[test]
    fn test_sf_arg_too_big() {
        let sf = |arg: u64| move |x: Hypergeometric| x.sf(arg);
        test_exact(0, 0, 0, 0.0, sf(0));
    }

    #[test]
    fn test_sf_arg_too_small() {
        let sf = |arg: u64| move |x: Hypergeometric| x.sf(arg);
        test_exact(2, 2, 2, 1.0, sf(0));
    }

    #[test]
    fn test_discrete() {
        density_util::check_discrete_distribution(&create_ok(5, 4, 3), 4);
        density_util::check_discrete_distribution(&create_ok(3, 2, 1), 2);
    }

    #[test]
    fn test_inverse_cdf() {
        let invcdf = |arg: f64| move |x: Hypergeometric| x.inverse_cdf(arg);
        test_exact(10, 2, 5, 1, invcdf(0.5));
        test_exact(100, 2, 5, 0, invcdf(0.5));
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
    /// (population, successes, draws, x)
    type VoptIn = (u64, u64, u64, u64);
    type VoptOut = f64;

    fn vopt_pre(x: &VoptIn) -> bool {
        // `new` accepts it, and `min()` does not overflow (`draws + successes`).
        x.1 <= x.0 && x.2 <= x.0 && x.0 <= 1 << 32
    }

    /// An `x` within about `w` standard deviations of the mean.
    fn vopt_near_mean(rng: &mut VoptRng, n: u64, k: u64, d: u64, w: f64) -> u64 {
        let (nf, kf, df) = (n as f64, k as f64, d as f64);
        let mean = kf * df / nf;
        let sd = (mean * (1.0 - kf / nf) * (nf - df) / (nf - 1.0).max(1.0)).sqrt();
        let u = rng.below(2001) as f64 / 1000.0 - 1.0;
        (mean + u * (w * sd + 1.0)).round().max(0.0) as u64
    }

    fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn {
        if realistic {
            let (n, k, d) = match rng.below(3) {
                // gene-set enrichment: genome, gene set, hits
                0 => (5_000 + rng.below(20_000), 10 + rng.below(490), 20 + rng.below(980)),
                // acceptance sampling: lot, defectives, sample
                1 => {
                    let n = 50 + rng.below(1_950);
                    (n, 1 + rng.below(n / 10), 5 + rng.below(n / 5))
                }
                // Fisher's exact test: 2x2 table with comparable margins
                _ => {
                    let n = 20 + rng.below(980);
                    (n, n / 4 + rng.below(n / 2), n / 4 + rng.below(n / 2))
                }
            };
            (n, k, d, vopt_near_mean(rng, n, k, d, 3.0))
        } else {
            let n = match rng.below(6) {
                0 => rng.below(4),
                1 | 2 => rng.below(40),
                3 => 160 + rng.below(30), // around the factorial table's end
                4 => rng.below(3_000),
                _ => rng.below(1_000_000),
            };
            let mut part = |rng: &mut VoptRng| match rng.below(6) {
                0 => rng.below(4).min(n),
                1 => n - rng.below(4).min(n),
                2 => n / 2,
                _ => rng.below(n + 1),
            };
            let k = part(rng);
            let d = part(rng);
            let lo = (k + d).saturating_sub(n);
            let hi = k.min(d);
            let x = match rng.below(8) {
                0 => rng.edgy_u64(),
                1 => lo.saturating_sub(1),
                2 => lo + rng.below(4),
                3 => hi.saturating_sub(rng.below(4)),
                4 => lo + rng.below(hi - lo + 1),
                5 => vopt_near_mean(rng, n.max(1), k, d, 40.0),
                _ => vopt_near_mean(rng, n.max(1), k, d, 5.0),
            };
            (n, k, d, x)
        }
    }

    fn vopt_run(x: &mut VoptIn) -> VoptOut {
        Hypergeometric::new(x.0, x.1, x.2).unwrap().cdf(x.3)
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
