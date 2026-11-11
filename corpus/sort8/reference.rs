//! Sort 8 values in place, ascending.

/// Insertion sort.
pub fn sort8(a: &mut [u32; 8]) {
    let mut i = 1;
    while i < 8 {
        let mut j = i;
        while j > 0 && a[j - 1] > a[j] {
            a.swap(j - 1, j);
            j -= 1;
        }
        i += 1;
    }
}
