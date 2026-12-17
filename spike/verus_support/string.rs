use vstd::prelude::*;
verus! {
fn count_a(s: &str) -> (r: usize) {
    let b = s.as_bytes(); let mut c: usize = 0; let mut i: usize = 0;
    while i < b.len() invariant c <= i, i <= b.len() decreases b.len() - i { if b[i] == 97 { c += 1; } i += 1; }
    c
}
fn main() {}
} // verus!
