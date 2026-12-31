use crate::distribution::{Discrete, DiscreteCDF};
use crate::function::factorial;
use crate::statistics::*;
use core::cmp;
#[cfg(not(feature = "std"))]
use num_traits::Float as _;
#[allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::vopt_ieee64::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::{fold_post, fold_prefix};

verus! {

pub uninterp spec fn vopt_box_ln_factorial(x: u64) -> f64;
pub open spec fn hyp_sf_lnf(x: int) -> f64 { canon(vopt_box_ln_factorial(x as u64)) }
pub open spec fn hyp_sf_lnbin(n: int, k: int) -> f64 { fsub(fsub(hyp_sf_lnf(n), hyp_sf_lnf(k)), hyp_sf_lnf(n - k)) }
pub open spec fn hyp_sf_min(n: int, s: int, d: int) -> int { if d + s >= n { d + s - n } else { 0 } }
pub open spec fn hyp_sf_max(s: int, d: int) -> int { if s <= d { s } else { d } }
pub open spec fn hyp_sf_term(n: int, s: int, d: int, i: int) -> f64 {
    fexp(fsub(fadd(hyp_sf_lnbin(s, i), hyp_sf_lnbin(n - s, d - i)), hyp_sf_lnbin(n, d)))
}
pub open spec fn hyp_sf_sum(n: int, s: int, d: int, x: int, hi: int) -> f64
    decreases hi - x
{
    if hi <= x { 0.0f64 } else { fadd(hyp_sf_sum(n, s, d, x, hi - 1), hyp_sf_term(n, s, d, hi)) }
}
pub open spec fn hyp_sf_exact(n: int, s: int, d: int, x: int) -> f64 {
    if x < hyp_sf_min(n, s, d) { 1.0f64 }
    else if x >= hyp_sf_max(s, d) { 0.0f64 }
    else { hyp_sf_sum(n, s, d, x, hyp_sf_max(s, d)) }
}
pub open spec fn hyp_sf_rsum(n: int, s: int, d: int, x: int, hi: int) -> real
    decreases hi - x
{
    if hi <= x { 0 as real } else { hyp_sf_rsum(n, s, d, x, hi - 1) + fval(hyp_sf_term(n, s, d, hi)) }
}
pub open spec fn hyp_sf_rabs_sum(n: int, s: int, d: int, x: int, hi: int) -> real
    decreases hi - x
{
    if hi <= x { 0 as real } else { hyp_sf_rabs_sum(n, s, d, x, hi - 1) + rabs(fval(hyp_sf_term(n, s, d, hi))) }
}
pub open spec fn hyp_sf_summable(n: int, s: int, d: int, x: int, hi: int) -> bool {
    hyp_sf_min(n, s, d) <= x < hi
        && (forall|i: int| x < i <= hi ==> fin(#[trigger] hyp_sf_term(n, s, d, i)))
        && hyp_sf_rabs_sum(n, s, d, x, hi) <= MAXF() / (4096 as real)
}
/// private fields of `Hypergeometric`, readable in its public contracts (added by vopt)
pub closed spec fn vopt_field_Hypergeometric_draws(x: Hypergeometric) -> u64 { x.draws }
pub closed spec fn vopt_field_Hypergeometric_population(x: Hypergeometric) -> u64 { x.population }
pub closed spec fn vopt_field_Hypergeometric_successes(x: Hypergeometric) -> u64 { x.successes }

/// The partial results of a fold adding the terms `x + 1, x + 2, ...` are `hyp_sf_sum`.
proof fn lemma_hyp_sf_partial(bs: Seq<f64>, n: int, s: int, d: int, x: int, m: nat)
    requires
        m < bs.len(),
        bs[0] == 0.0f64,
        forall|j: int| 0 <= j < bs.len() - 1 ==> same(#[trigger] bs[j + 1], fadd(bs[j], hyp_sf_term(n, s, d, x + 1 + j))),
    ensures
        same(bs[m as int], hyp_sf_sum(n, s, d, x, x + m)),
    decreases m
{
    broadcast use group_ieee64;
    if m > 0 {
        lemma_hyp_sf_partial(bs, n, s, d, x, (m - 1) as nat);
        assert(same(bs[(m - 1) + 1], fadd(bs[m - 1], hyp_sf_term(n, s, d, x + 1 + (m - 1)))));
    }
}

broadcast proof fn lemma_hyp_sf_fold<F: FnMut(f64, u64) -> f64>(
    items: Seq<u64>, produces: Seq<bool>, f: F, r: f64, n: int, s: int, d: int, x: int, hi: int)
    requires
        #[trigger] fold_post(items, produces, 0.0f64, f, r),
        items.len() == hi - x,
        forall|j: int| 0 <= j < items.len() ==> #[trigger] items[j] == x + 1 + j,
        forall|a: f64, i: u64, o: f64| #[trigger] f.ensures((a, i), o) ==> same(o, fadd(a, hyp_sf_term(n, s, d, i as int))),
    ensures
        same(r, #[trigger] hyp_sf_sum(n, s, d, x, hi)),
{
    let bs = choose|bs: Seq<f64>| #![trigger bs.len()] #![trigger bs.last()] fold_prefix(items, produces, 0.0f64, f, bs)
        && bs.len() == items.len() + 1 && r == bs.last();
    assert forall|j: int| 0 <= j < bs.len() - 1 implies same(#[trigger] bs[j + 1], fadd(bs[j], hyp_sf_term(n, s, d, x + 1 + j))) by {
        assert(items[j] == x + 1 + j);
        assert(f.ensures((bs[j], items[j]), bs[j + 1]));
    }
    lemma_hyp_sf_partial(bs, n, s, d, x, items.len());
}

} // verus!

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
verus! {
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

    #[inline(never)]
    fn sum_terms<const SLOTS: usize>(&self, x: u64) -> f64 {
        let failures = self.population - self.successes;
        let mut cache = LnFactorialCache::<SLOTS>::new();
        let ln_population = factorial::ln_factorial(self.population);
        let ln_denom = cache.ln_binomial(ln_population, self.population, self.draws);
        let ln_successes = cache.ln_factorial(self.successes);
        let ln_failures = cache.ln_factorial(failures);
        let mut sum = 0.0;
        let mut i = 0;
        while i <= x {
            sum += (cache.ln_binomial(ln_successes, self.successes, i)
                + cache.ln_binomial(ln_failures, failures, self.draws - i)
                - ln_denom)
                .exp();
            i += 1;
        }
        sum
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
    #[verifier::external_body]
    fn cdf(&self, x: u64) -> f64 {
        if x < self.min() {
            0.0
        } else if x >= self.max() {
            1.0
        } else {
            if x < 32 {
                self.sum_terms::<16>(x)
            } else {
                self.sum_terms::<512>(x)
            }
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
            vopt_field_Hypergeometric_successes(*self) <= vopt_field_Hypergeometric_population(*self),
            vopt_field_Hypergeometric_draws(*self) <= vopt_field_Hypergeometric_population(*self),
            vopt_field_Hypergeometric_draws(*self) + vopt_field_Hypergeometric_successes(*self) <= u64::MAX,
        ensures
            same(r, hyp_sf_exact(vopt_field_Hypergeometric_population(*self) as int, vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int, x as int)),
    {
        let max = self.max();
        if x < self.min() {
            1.0
        } else if x >= max {
            0.0
        } else {
            let failures = self.population - self.successes;
            // The arguments of the four `ln_factorial` calls per term run over four ranges of
            // `terms` consecutive integers, one of which is `0..terms`. Tabulate that range and
            // every other range that continues it.
            let terms = max - x;
            let gap = if self.successes <= self.draws {
                self.draws - self.successes
            } else {
                self.successes - self.draws
            };
            let rest = failures - (self.draws - (x + 1));
            let mut len = terms;
            len = extend_table(len, gap, terms);
            len = extend_table(len, x + 1, terms);
            len = extend_table(len, gap, terms);
            len = extend_table(len, rest, terms);
            if len <= 64 {
                self.sum_above::<64>(x, max, len)
            } else if len <= 256 {
                self.sum_above::<256>(x, max, len)
            } else {
                self.sum_above::<1024>(x, max, len)
            }
        }
    }
}

/// Number of terms whose exponents are computed before they are summed.
const TERM_BLOCK: usize = 32;

/// The argument of `exp` in `hyp_sf_term`.
spec fn hyp_sf_exponent(n: int, s: int, d: int, i: int) -> f64 {
    fsub(fadd(hyp_sf_lnbin(s, i), hyp_sf_lnbin(n - s, d - i)), hyp_sf_lnbin(n, d))
}

/// Length of a table `0..len` after adding `start..start + terms`, if that leaves no gap.
#[inline]
fn extend_table(len: u64, start: u64, terms: u64) -> u64 {
    let end = start.saturating_add(terms);
    if start <= len && end > len { end } else { len }
}

/// `ln_factorial(v)`, read from `table` if it is long enough.
#[inline]
fn tabulated_ln_factorial(table: &[f64], v: u64) -> (r: f64)
    requires
        forall|j: int| 0 <= j < table@.len() ==> same(#[trigger] table@[j], hyp_sf_lnf(j)),
    ensures
        same(r, hyp_sf_lnf(v as int)),
{
    if v < table.len() as u64 {
        table[v as usize]
    } else {
        ln_factorial_call(v)
    }
}

/// `ln_factorial(v)` as a call: inlined, it keeps constants in registers that `ln_gamma` has to
/// save next to earlier results, and each call then waits for the one before.
#[inline(never)]
fn ln_factorial_call(v: u64) -> (r: f64)
    ensures
        same(r, hyp_sf_lnf(v as int)),
{
    factorial::ln_factorial(v)
}

/// `ln_binomial(n, k)` for `k <= n`, given `ln_n = ln_factorial(n)`.
#[inline]
fn tabulated_ln_binomial(table: &[f64], ln_n: f64, n: u64, k: u64) -> (r: f64)
    requires
        k <= n,
        same(ln_n, hyp_sf_lnf(n as int)),
        forall|j: int| 0 <= j < table@.len() ==> same(#[trigger] table@[j], hyp_sf_lnf(j)),
    ensures
        same(r, hyp_sf_lnbin(n as int, k as int)),
{
    broadcast use group_ieee64;
    ln_n - tabulated_ln_factorial(table, k) - tabulated_ln_factorial(table, n - k)
}

impl Hypergeometric {
    /// Sums the probabilities of `x + 1..=max`, with `ln_factorial` tabulated for arguments below
    /// `len` (at most `SLOTS`).
    #[inline(never)]
    fn sum_above<const SLOTS: usize>(&self, x: u64, max: u64, len: u64) -> (r: f64)
        requires
            self.successes <= self.population,
            self.draws <= self.population,
            hyp_sf_min(self.population as int, self.successes as int, self.draws as int) <= x < max,
            max == hyp_sf_max(self.successes as int, self.draws as int),
        ensures
            same(r, hyp_sf_sum(self.population as int, self.successes as int, self.draws as int, x as int, max as int)),
    {
        broadcast use group_ieee64;
        let ghost (n, s, d) = (self.population as int, self.successes as int, self.draws as int);
        let failures = self.population - self.successes;
        let mut slots = [0.0f64; SLOTS];
        let len = if len < SLOTS as u64 { len as usize } else { SLOTS };
        let mut v: usize = 0;
        while v < len
            invariant
                v <= len <= SLOTS,
                forall|j: int| 0 <= j < v ==> same(#[trigger] slots@[j], hyp_sf_lnf(j)),
            decreases len - v
        {
            slots[v] = factorial::ln_factorial(v as u64);
            v += 1;
        }
        let (table, _) = slots.split_at(len);
        let ln_denom = factorial::ln_binomial(self.population, self.draws);
        let ln_successes = tabulated_ln_factorial(table, self.successes);
        let ln_failures = tabulated_ln_factorial(table, failures);
        let mut sum = 0.0;
        let mut exponents = [0.0f64; TERM_BLOCK];
        let mut i = x;
        // Keeping `sum` out of the loop that calls `ln_factorial` lets the CPU overlap the calls.
        while i < max
            invariant
                n == self.population, s == self.successes, d == self.draws,
                s <= n, d <= n, failures == n - s,
                hyp_sf_min(n, s, d) <= x <= i <= max,
                max == hyp_sf_max(s, d),
                forall|j: int| 0 <= j < table@.len() ==> same(#[trigger] table@[j], hyp_sf_lnf(j)),
                same(ln_denom, hyp_sf_lnbin(n, d)),
                same(ln_successes, hyp_sf_lnf(s)),
                same(ln_failures, hyp_sf_lnf(n - s)),
                same(sum, hyp_sf_sum(n, s, d, x as int, i as int)),
            decreases max - i
        {
            let left = max - i;
            let size = if left < TERM_BLOCK as u64 { left as usize } else { TERM_BLOCK };
            let mut j: usize = 0;
            while j < size
                invariant
                    n == self.population, s == self.successes, d == self.draws,
                    s <= n, d <= n, failures == n - s,
                    hyp_sf_min(n, s, d) <= x <= i,
                    i + size <= max,
                    max == hyp_sf_max(s, d),
                    j <= size <= TERM_BLOCK,
                    forall|j: int| 0 <= j < table@.len() ==> same(#[trigger] table@[j], hyp_sf_lnf(j)),
                    same(ln_denom, hyp_sf_lnbin(n, d)),
                    same(ln_successes, hyp_sf_lnf(s)),
                    same(ln_failures, hyp_sf_lnf(n - s)),
                    forall|k: int| 0 <= k < j ==> same(#[trigger] exponents@[k], hyp_sf_exponent(n, s, d, i + 1 + k)),
                decreases size - j
            {
                broadcast use group_ieee64;
                let hits = i + 1 + j as u64;
                exponents[j] = tabulated_ln_binomial(table, ln_successes, self.successes, hits)
                    + tabulated_ln_binomial(table, ln_failures, failures, self.draws - hits)
                    - ln_denom;
                j += 1;
            }
            let mut j: usize = 0;
            while j < size
                invariant
                    x <= i,
                    i + size <= max,
                    j <= size <= TERM_BLOCK,
                    forall|k: int| 0 <= k < size ==> same(#[trigger] exponents@[k], hyp_sf_exponent(n, s, d, i + 1 + k)),
                    same(sum, hyp_sf_sum(n, s, d, x as int, i + j)),
                decreases size - j
            {
                broadcast use group_ieee64;
                proof {
                    assert(same(exponents@[j as int], hyp_sf_exponent(n, s, d, i + 1 + j)));
                }
                sum += exponents[j].exp();
                j += 1;
            }
            i += size as u64;
        }
        sum
    }
}
} // verus!

verus! {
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
            vopt_field_Hypergeometric_draws(*self) + vopt_field_Hypergeometric_successes(*self) <= u64::MAX,
        ensures
            r == hyp_sf_min(vopt_field_Hypergeometric_population(*self) as int, vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int),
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
            r == hyp_sf_max(vopt_field_Hypergeometric_successes(*self) as int, vopt_field_Hypergeometric_draws(*self) as int),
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

struct LnFactorialCache<const SLOTS: usize> {
    slots: [(u64, f64); SLOTS],
}

impl<const SLOTS: usize> LnFactorialCache<SLOTS> {
    #[inline]
    fn ln_binomial(&mut self, ln_n: f64, n: u64, k: u64) -> f64 {
        if k > n {
            f64::NEG_INFINITY
        } else {
            ln_n - self.ln_factorial(k) - self.ln_factorial(n - k)
        }
    }
    #[inline]
    fn ln_factorial(&mut self, x: u64) -> f64 {
        let slot = (x % SLOTS as u64) as usize;
        let (key, value) = self.slots[slot];
        if key == x {
            value
        } else {
            let value = factorial::ln_factorial(x);
            self.slots[slot] = (x, value);
            value
        }
    }
    #[inline]
    fn new() -> Self {
        let mut slots = [(0u64, 0.0f64); SLOTS];
        slots[0] = (0, factorial::ln_factorial(0));
        LnFactorialCache { slots }
    }
}

impl<const SLOTS: usize> LnFactorialCache<SLOTS> {}

impl<const SLOTS: usize> LnFactorialCache<SLOTS> {}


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
        let &(n, k, d, _) = x;
        k <= n && d <= n && k.checked_add(d).is_some()
    }

    fn vopt_gen(rng: &mut VoptRng, realistic: bool) -> VoptIn {
        if realistic {
            // One-sided enrichment / Fisher p-values: 2x2 tables of 20..200 observations, and
            // gene-set or audit samples from populations up to about 20000. `x` is an observed
            // count, mostly near or above the mean.
            let (n, k, d) = if rng.below(5) < 2 {
                let n = 20 + rng.below(181);
                (n, n / 10 + rng.below(n * 4 / 5), n / 10 + rng.below(n * 4 / 5))
            } else {
                let n = (200u64 << rng.below(7)) + rng.below(200);
                (n, 5 + rng.below(n.min(2000) / 3), 10 + rng.below(n.min(3000) / 3))
            };
            let (nf, kf, df) = (n as f64, k as f64, d as f64);
            let mean = kf * df / nf;
            let sd = (mean * (1.0 - kf / nf) * (nf - df) / (nf - 1.0)).sqrt();
            let z = rng.below(6001) as f64 / 1000.0 - 1.5;
            let x = (mean + z * sd).max(0.0) as u64;
            (n, k, d, x.min(k.min(d)))
        } else {
            let n = match rng.below(6) {
                0 => rng.below(6),
                1 => rng.below(40),
                2 => 165 + rng.below(12),
                3 => 170 + rng.below(3000),
                4 => 1u64 << (10 + rng.below(43)),
                _ => rng.below(1 << 40),
            };
            // One of the two counts stays small so that the support has at most 400 values.
            let small = |rng: &mut VoptRng| {
                let c = rng.below(400).min(n);
                match rng.below(8) { 0 => 0, 1 => n, 2 => n - c, _ => c }
            };
            let any = |rng: &mut VoptRng| match rng.below(8) {
                0 => 0,
                1 => n,
                2 => n / 2,
                _ => rng.below(n.saturating_add(1)),
            };
            let (a, b) = (small(rng), any(rng));
            let (k, d) = if rng.below(2) == 0 { (a, b) } else { (b, a) };
            let lo = (k + d).saturating_sub(n);
            let hi = k.min(d);
            let x = match rng.below(12) {
                0 => rng.edgy_u64(),
                1 => lo.saturating_sub(1),
                2 => lo,
                3 => hi,
                4 => hi.saturating_sub(1),
                5 => hi.saturating_add(1),
                6 => ((k as f64) * (d as f64) / (n.max(1) as f64)) as u64,
                _ => lo + rng.below(hi - lo + 1),
            };
            (n, k, d, x)
        }
    }

    fn vopt_run(x: &mut VoptIn) -> VoptOut {
        let &mut (n, k, d, q) = x;
        Hypergeometric::new(n, k, d).unwrap().sf(q)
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
