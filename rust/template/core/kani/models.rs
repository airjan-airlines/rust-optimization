//! Kani-friendly models of std internals, substituted with `#[kani::stub]` in string harnesses
//! (on both sides of the miter, so reference and candidate see the same model).
//!
//! Every model here must be *exactly* equivalent to the std function it replaces, for every
//! input, not just ASCII. That is checked by `vlab_models` (differential test against std,
//! exhaustive where the domain is small) and recorded as an assumption of every proof that
//! uses them: "assumes the std models in models.rs are faithful".
//!
//! Why they help: std's versions are optimized for real CPUs (word-at-a-time scans with
//! pointer-alignment arithmetic), which CBMC turns into very large formulas.
#![allow(dead_code)]

/// `core::slice::memchr::memchr`: index of the first `x` in `text`. The std version reads a
/// `usize` at a time after aligning the pointer.
pub fn memchr(x: u8, text: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < text.len() {
        if text[i] == x {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `core::slice::memchr::memrchr`: index of the last `x` in `text`.
pub fn memrchr(x: u8, text: &[u8]) -> Option<usize> {
    let mut i = text.len();
    while i > 0 {
        i -= 1;
        if text[i] == x {
            return Some(i);
        }
    }
    None
}
