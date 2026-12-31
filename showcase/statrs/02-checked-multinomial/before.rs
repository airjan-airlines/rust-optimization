// statrs 0.19.1, src/function/factorial.rs — changed functions, BEFORE
// ...
/// Computes the multinomial coefficient: `n choose n1, n2, n3, ...`
///
/// Returns `None` if the elements in `ni` do not sum to `n`.
pub fn checked_multinomial(n: u64, ni: &[u64]) -> Option<f64> {
    let (sum, ret) = ni.iter().fold((0, ln_factorial(n)), |acc, &x| {
        (acc.0 + x, acc.1 - ln_factorial(x))
    });

    if sum == n {
        Some((0.5 + ret.exp()).floor())
    } else {
        None
    }
}

// Initialization for pre-computed cache of 171 factorial
// values 0!...170!
const FCACHE: [f64; MAX_FACTORIAL + 1] = {
