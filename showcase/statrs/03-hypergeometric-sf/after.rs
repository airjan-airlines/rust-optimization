// src/distribution/hypergeometric.rs — changed functions, AFTER (plain Rust, as merged)
// ...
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

    #[inline(never)]
    fn sum_above<const SLOTS: usize>(&self, x: u64, max: u64, len: u64) -> f64 {
        let failures = self.population - self.successes;
        let mut slots = [0.0f64; SLOTS];
        let len = if len < SLOTS as u64 {
            len as usize
        } else {
            SLOTS
        };
        let mut v: usize = 0;
        while v < len {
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
        while i < max {
            let left = max - i;
            let size = if left < TERM_BLOCK as u64 {
                left as usize
            } else {
                TERM_BLOCK
            };
            let mut j: usize = 0;
            while j < size {
                let hits = i + 1 + j as u64;
                exponents[j] = tabulated_ln_binomial(table, ln_successes, self.successes, hits)
                    + tabulated_ln_binomial(table, ln_failures, failures, self.draws - hits)
                    - ln_denom;
                j += 1;
            }
            let mut j: usize = 0;
            while j < size {
                sum += exponents[j].exp();
                j += 1;
            }
            i += size as u64;
        }
        sum
    }
}

impl core::fmt::Display for Hypergeometric {

// ...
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
    fn sf(&self, x: u64) -> f64 {
        let max = self.max();
        if x < self.min() {
            1.0
        } else if x >= max {
            0.0
        } else {
            let failures = self.population - self.successes;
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

// ...
impl<const SLOTS: usize> LnFactorialCache<SLOTS> {}

impl<const SLOTS: usize> LnFactorialCache<SLOTS> {}

const TERM_BLOCK: usize = 32;

#[inline]
fn extend_table(len: u64, start: u64, terms: u64) -> u64 {
    let end = start.saturating_add(terms);
    if start <= len && end > len { end } else { len }
}

#[inline(never)]
fn ln_factorial_call(v: u64) -> f64 {
    factorial::ln_factorial(v)
}

#[inline]
fn tabulated_ln_binomial(table: &[f64], ln_n: f64, n: u64, k: u64) -> f64 {
    ln_n - tabulated_ln_factorial(table, k) - tabulated_ln_factorial(table, n - k)
}

#[inline]
fn tabulated_ln_factorial(table: &[f64], v: u64) -> f64 {
    if v < table.len() as u64 {
        table[v as usize]
    } else {
        ln_factorial_call(v)
    }
}
