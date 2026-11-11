//! BUG: drops comparator (3, 4) from the last layer; 69% of permutations come out unsorted.
//! Expected catcher: property tests.

#[inline(always)]
fn cx(a: &mut [u32; 8], i: usize, j: usize) {
    let x = a[i];
    let y = a[j];
    a[i] = x.min(y);
    a[j] = x.max(y);
}

pub fn sort8(a: &mut [u32; 8]) {
    cx(a, 0, 2); cx(a, 1, 3); cx(a, 4, 6); cx(a, 5, 7);
    cx(a, 0, 4); cx(a, 1, 5); cx(a, 2, 6); cx(a, 3, 7);
    cx(a, 0, 1); cx(a, 2, 3); cx(a, 4, 5); cx(a, 6, 7);
    cx(a, 2, 4); cx(a, 3, 5);
    cx(a, 1, 4); cx(a, 3, 6);
    cx(a, 1, 2); cx(a, 5, 6);
}
