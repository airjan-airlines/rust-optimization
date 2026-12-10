//! Lifted reference for the varint corpus case: the original code plus specs and proofs.
use vstd::prelude::*;

verus! {

/// Number of 7-bit groups left in x.
pub open spec fn groups(x: u64) -> nat
    decreases x via groups_decreases
{
    if x == 0 { 0 } else { 1 + groups(x >> 7u64) }
}

#[via_fn]
pub proof fn groups_decreases(x: u64) {
    if x != 0 {
        assert(x >> 7u64 < x) by (bit_vector) requires x != 0u64;
    }
}

/// Bytes in the varint encoding of v.
pub open spec fn spec_encoded_len(v: u64) -> nat {
    1 + groups(v >> 7u64)
}

pub proof fn lemma_encoded_len_le_10(v: u64)
    ensures spec_encoded_len(v) <= 10
{
    reveal_with_fuel(groups, 10);
    assert(v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 == 0) by (bit_vector);
}

/// Zigzag: 0, -1, 1, -2, ... -> 0, 1, 2, 3, ...
pub open spec fn spec_zigzag_encode(n: i64) -> u64 {
    if n >= 0 { (2 * n) as u64 } else { (-2 * n - 1) as u64 }
}

pub open spec fn spec_zigzag_decode(n: u64) -> i64 {
    if n & 1 == 0 { (n >> 1u64) as i64 } else { ((n >> 1u64) ^ u64::MAX) as i64 }
}

/// Number of bytes `encode` writes for `v` (1..=10).
pub fn encoded_len(v: u64) -> (r: usize)
    ensures r == spec_encoded_len(v)
{
    proof { lemma_encoded_len_le_10(v); }
    let mut n = 1;
    let mut x = v >> 7;
    while x != 0
        invariant n + groups(x) == spec_encoded_len(v), spec_encoded_len(v) <= 10,
        decreases x
    {
        assert(x >> 7u64 < x) by (bit_vector) requires x != 0u64;
        n += 1;
        x >>= 7;
    }
    n
}

/// Maps signed to unsigned so small magnitudes stay small: 0, -1, 1, -2 -> 0, 1, 2, 3.
pub fn zigzag_encode(n: i64) -> (r: u64)
    ensures r == spec_zigzag_encode(n)
{
    if n >= 0 {
        assert(n >= 0 ==> (n as u64).wrapping_mul(2) == (2 * n) as u64) by (bit_vector);
        (n as u64).wrapping_mul(2)
    } else {
        assert(n < 0 ==> ((n as u64) ^ u64::MAX).wrapping_mul(2).wrapping_add(1) == (-2 * n - 1) as u64) by (bit_vector);
        ((n as u64) ^ u64::MAX).wrapping_mul(2).wrapping_add(1)
    }
}

/// Inverse of `zigzag_encode`.
pub fn zigzag_decode(n: u64) -> (r: i64)
    ensures r == spec_zigzag_decode(n)
{
    if n & 1 == 0 {
        (n >> 1) as i64
    } else {
        ((n >> 1) ^ u64::MAX) as i64
    }
}

} // verus!

// Not yet lifted: checked by tests only.

/// Writes the varint encoding of `v` into `out` and returns the number of bytes written.
/// Bytes past the encoding are left untouched.
pub fn encode(v: u64, out: &mut [u8; 10]) -> usize {
    let mut x = v;
    let mut i = 0;
    loop {
        let byte = (x & 0x7f) as u8;
        x >>= 7;
        if x == 0 {
            out[i] = byte;
            return i + 1;
        }
        out[i] = byte | 0x80;
        i += 1;
    }
}

/// Reads one varint from the front of `buf`: (value, bytes consumed).
/// Reads at most 10 bytes; overlong encodings such as [0x80, 0x00] are accepted.
/// @bound buf 11
/// @unwind 12
/// @bench one_byte [0x05u8]
/// @bench max_u64 [0xffu8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01]
pub fn decode(buf: &[u8]) -> Result<(u64, usize), DecodeError> {
    let mut result: u64 = 0;
    let mut i: usize = 0;
    while i < 10 {
        if i >= buf.len() {
            return Err(DecodeError::Truncated);
        }
        let b = buf[i];
        if i == 9 {
            if b & 0x80 != 0 {
                return Err(DecodeError::TooLong);
            }
            if b > 0x01 {
                return Err(DecodeError::Overflow);
            }
        }
        result |= ((b & 0x7f) as u64) << (7 * i);
        if b & 0x80 == 0 {
            return Ok((result, i + 1));
        }
        i += 1;
    }
    Err(DecodeError::TooLong)
}
