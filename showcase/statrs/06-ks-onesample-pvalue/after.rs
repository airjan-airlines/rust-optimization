// src/stats_tests/ks_test.rs — changed functions, AFTER (plain Rust, as merged)
// ...
}

fn onesample_birnbaum_tingey_onesided_pvalue(d: f64, n: f64) -> f64 {
    let e = 1.0 - d;
    let last = (n * e).floor() as u64;
    let size = n as u64;
    let size_i32 = n as i32;
    let low_end = if last < size { last } else { size };
    let gap = (size - low_end).saturating_sub(low_end + 1);
    let ln_fact = ln_factorial_table(size, low_end, gap);
    let high_end = size - gap;
    let ln_fact_n = ln_fact[high_end as usize];
    let mut sum = 0.0;
    for j in 0..=last {
        let binomial = if j > size {
            0.0
        } else {
            (0.5 + (ln_fact_n - ln_fact[j as usize] - ln_fact[(high_end - j) as usize]).exp())
                .floor()
        };
        let x = j as f64 / n;
        sum += binomial * (x + d).powi(j as i32 - 1) * (e - x).powi(size_i32 - j as i32);
    }
    d * sum
}

fn ln_factorial_table(n: u64, low_end: u64, gap: u64) -> Vec<f64> {
    let mut table: Vec<f64> = Vec::with_capacity((n - gap + 1) as usize);
    for k in 0..=low_end {
        table.push(factorial::ln_factorial(k));
    }
    for i in low_end + 1..n - gap + 1 {
        table.push(factorial::ln_factorial(i + gap));
    }
    table
}

fn onesample_kolmogorov_twosided_pvalue(d: f64, n: f64) -> f64 {
    // Kolmogorov (1933)
    // https://en.wikipedia.org/wiki/Kolmogorov%E2%80%93Smirnov_test#Kolmogorov_distribution
