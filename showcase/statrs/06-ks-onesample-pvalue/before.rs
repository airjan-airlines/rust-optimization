// statrs 0.19.1, src/stats_tests/ks_test.rs — changed functions, BEFORE
// ...
}

fn onesample_birnbaum_tingey_onesided_pvalue(d: f64, n: f64) -> f64 {
    // Birnbaum & Tingey (1951)
    let mut sum = 0.0;
    for j in 0..=(n * (1.0 - d)).floor() as u64 {
        sum += factorial::binomial(n as u64, j)
            * (j as f64 / n + d).powi(j as i32 - 1)
            * (1.0 - d - j as f64 / n).powi(n as i32 - j as i32);
    }
    d * sum
}

fn onesample_kolmogorov_twosided_pvalue(d: f64, n: f64) -> f64 {
    // Kolmogorov (1933)
    // https://en.wikipedia.org/wiki/Kolmogorov%E2%80%93Smirnov_test#Kolmogorov_distribution
