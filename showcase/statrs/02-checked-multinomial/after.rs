// src/function/factorial.rs — changed functions, AFTER (plain Rust, as merged)
// ...
/// Computes the multinomial coefficient: `n choose n1, n2, n3, ...`
///
/// Returns `None` if the elements in `ni` do not sum to `n`.
pub fn checked_multinomial(n: u64, ni: &[u64]) -> Option<f64> {
    let (sum, ret) = if ni.len() < LN_CACHE_MIN_LEN {
        ni.iter().fold(
            (0, ln_factorial(n)),
            |acc: (u64, f64), &x: &u64| -> (u64, f64) { (acc.0 + x, acc.1 - ln_factorial(x)) },
        )
    } else {
        sum_and_ln_cached(n, ni)
    };
    if sum == n {
        Some((0.5 + ret.exp()).floor())
    } else {
        None
    }
}

const LN_CACHE_MIN_LEN: usize = 8;

const LN_CACHE_SLOTS: usize = 16;

#[inline(never)]
fn ln_factorial_large(x: u64) -> f64 {
    ln_factorial(x)
}

#[inline(never)]
fn sum_and_ln_cached(n: u64, ni: &[u64]) -> (u64, f64) {
    let mut slots = [(0u64, 0.0f64); LN_CACHE_SLOTS];
    slots[0] = (1, 0.0);
    let mut sum: u64 = 0;
    let mut ret = ln_factorial(n);
    for &x in ni {
        sum += x;
        let slot = (x % LN_CACHE_SLOTS as u64) as usize;
        let (key, value) = slots[slot];
        let ln_x = if key == x {
            value
        } else {
            let value = if x > MAX_FACTORIAL as u64 {
                ln_factorial_large(x)
            } else {
                ln_factorial(x)
            };
            slots[slot] = (x, value);
            value
        };
        ret = ret - ln_x;
    }
    (sum, ret)
}

// Initialization for pre-computed cache of 171 factorial
// values 0!...170!
const FCACHE: [f64; MAX_FACTORIAL + 1] = {
