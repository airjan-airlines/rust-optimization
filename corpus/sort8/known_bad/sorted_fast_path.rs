//! BUG: an "already sorted" fast path that forgets to check the last pair (a[6] <= a[7]).
//! Only inputs whose first seven values are already sorted are affected (about 1 in 5040).
//! Expected catcher: Kani (random testing rarely hits it).

#[inline(always)]
fn cx(a: &mut [u32; 8], i: usize, j: usize) {
    let x = a[i];
    let y = a[j];
    a[i] = x.min(y);
    a[j] = x.max(y);
}

pub fn sort8(a: &mut [u32; 8]) {
    if a[0] <= a[1] && a[1] <= a[2] && a[2] <= a[3] && a[3] <= a[4] && a[4] <= a[5] && a[5] <= a[6] {
        return;
    }
    cx(a, 0, 2); cx(a, 1, 3); cx(a, 4, 6); cx(a, 5, 7);
    cx(a, 0, 4); cx(a, 1, 5); cx(a, 2, 6); cx(a, 3, 7);
    cx(a, 0, 1); cx(a, 2, 3); cx(a, 4, 5); cx(a, 6, 7);
    cx(a, 2, 4); cx(a, 3, 5);
    cx(a, 1, 4); cx(a, 3, 6);
    cx(a, 1, 2); cx(a, 3, 4); cx(a, 5, 6);
}
