// src/distribution/binomial/mod.rs — changed functions, AFTER (plain Rust, as merged)
// ...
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
    fn entropy(&self) -> Option<f64> {
        let entr = if self.p == 0.0 || self.p == 1.0 {
            0.0
        } else {
            if self.n < 32 {
                entropy_sum::<32>(self.p, self.n)
            } else if self.n < 171 {
                entropy_sum::<171>(self.p, self.n)
            } else if self.n < 1024 {
                entropy_sum::<1024>(self.p, self.n)
            } else {
                entropy_sum::<4096>(self.p, self.n)
            }
        };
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

// ...
        density_util::check_discrete_distribution(&create_ok(0.7, 10), 10);
    }
}

#[inline(never)]
fn entropy_sum<const N: usize>(p: f64, n: u64) -> f64 {
    let mut table = [0.0; N];
    let mut i = 0;
    while i < N && i as u64 <= n {
        table[i] = factorial::ln_factorial(i as u64);
        i += 1;
    }
    let ln_n = ln_factorial_cached(&table, n);
    let ln_p = p.ln();
    let ln_q = (1.0 - p).ln();
    let mut acc = 0.0;
    for x in 0..n + 1 {
        let ln_binomial = ln_n - ln_factorial_cached(&table, x)
            - ln_factorial_cached(&table, n - x);
        let pmf = (ln_binomial + x as f64 * ln_p + (n - x) as f64 * ln_q).exp();
        if pmf != 0.0 {
            acc -= pmf * pmf.ln();
        }
    }
    acc
}

#[inline(always)]
fn ln_factorial_cached<const N: usize>(table: &[f64; N], x: u64) -> f64 {
    if x < N as u64 { table[x as usize] } else { factorial::ln_factorial(x) }
}
