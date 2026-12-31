// src/stats_tests/mannwhitneyu.rs — changed functions, AFTER (plain Rust, as merged)
// ...
}

fn calc_mwu_exact_pvalue(u: f64, n1: usize, n2: usize) -> f64 {
    let k = n1.min(n2);
    let m = n1.max(n2);
    let max = k * m;
    let threshold = mwu_threshold(u, max);
    let below = threshold;
    let at_least = max + 1 - threshold;
    let upper = at_least <= below;
    let len = if upper { at_least } else { below };
    let fraction = match mwu_combinations(k, m) {
        Some(total) => {
            let tail = mwu_count_below(k, m, len);
            let numerator = if upper { tail } else { total - tail };
            // if k was set to n2, return back the compliment p-value
            numerator as f64 / total as f64
        }
        None => {
            let tail = mwu_fraction_below(k, m, len);
            if upper { tail } else { 1.0 - tail }
        }
    };
    if k == n1 { 1.0 - fraction } else { fraction }
}

fn mwu_combinations(k: usize, m: usize) -> Option<i64> {
    let mut total: i64 = 1;
    for i in 1..k + 1 {
        total = total.checked_mul((m + i) as i64)? / i as i64;
    }
    Some(total)
}

fn mwu_count_below(k: usize, m: usize, len: usize) -> i64 {
    if k == 0 || len == 0 {
        return if len > 0 { 1 } else { 0 };
    }
    let mut counts: Vec<i64> = vec![0i64; len];
    let ones = len.min(m + 1);
    for s in 0..ones {
        counts[s] = 1;
    }
    for i in 2..k + 1 {
        let mut s = len;
        while s > m + i {
            s -= 1;
            counts[s] -= counts[s - (m + i)];
        }
        for s in i..len {
            counts[s] += counts[s - i];
        }
    }
    counts.iter().sum()
}

fn mwu_fraction_below(k: usize, m: usize, len: usize) -> f64 {
    let mut rows: Vec<f64> = vec![0.0f64; (k + 1) * len];
    if len == 0 {
        return 0.0;
    }
    for i in 0..k + 1 {
        rows[i * len] = 1.0;
    }
    for j in 1..m + 1 {
        for i in 1..k + 1 {
            let with_largest = i as f64 / (i + j) as f64;
            let without_largest = j as f64 / (i + j) as f64;
            let row = i * len;
            let prev = row - len;
            for s in 0..len {
                let mut p = rows[row + s] * without_largest;
                if s >= j {
                    p = p + with_largest * rows[prev + (s - j)];
                }
                rows[row + s] = p;
            }
        }
    }
    let mut sum = 0.0;
    for s in 0..len {
        sum = sum + rows[k * len + s];
    }
    sum
}

fn mwu_threshold(u: f64, max: usize) -> usize {
    let guess = u as usize;
    if guess <= max && u <= guess as f64 && (guess == 0 || u > (guess - 1) as f64) {
        return guess;
        }

    let mut lo = 0;
    let mut hi = max + 1;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if u <= mid as f64 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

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
