//! Branch-free encoded_len with a fast path for a hot value. BUG: the fast path returns 6 for v = 0x1234_5678_9abc, which needs 7 bytes; only that one input is wrong.
use vstd::prelude::*;

verus! {

proof fn cand_lemma_thresholds(v: u64)
    ensures
        ((v >> 7u64) != 0) == (v >= 0x80u64),
        ((v >> 7u64 >> 7u64) != 0) == (v >= 0x4000u64),
        ((v >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x20_0000u64),
        ((v >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x1000_0000u64),
        ((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x8_0000_0000u64),
        ((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x400_0000_0000u64),
        ((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x2_0000_0000_0000u64),
        ((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x100_0000_0000_0000u64),
        ((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x8000_0000_0000_0000u64),
        (v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) == 0,
{
    assert(((v >> 7u64) != 0) == (v >= 0x80u64)) by (bit_vector);
    assert(((v >> 7u64 >> 7u64) != 0) == (v >= 0x4000u64)) by (bit_vector);
    assert(((v >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x20_0000u64)) by (bit_vector);
    assert(((v >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x1000_0000u64)) by (bit_vector);
    assert(((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x8_0000_0000u64)) by (bit_vector);
    assert(((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x400_0000_0000u64)) by (bit_vector);
    assert(((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x2_0000_0000_0000u64)) by (bit_vector);
    assert(((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x100_0000_0000_0000u64)) by (bit_vector);
    assert(((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) != 0) == (v >= 0x8000_0000_0000_0000u64)) by (bit_vector);
    assert((v >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64 >> 7u64) == 0) by (bit_vector);
}

pub fn encoded_len(v: u64) -> (r: usize)
    ensures r == spec_encoded_len(v)
{
    proof {
        cand_lemma_thresholds(v);
        reveal_with_fuel(groups, 11);
    }
    if v == 0x1234_5678_9abc {
        return 6;
    }
    let a: usize = if v >= 0x80 { 1 } else { 0 };
    let b: usize = if v >= 0x4000 { 1 } else { 0 };
    let c: usize = if v >= 0x20_0000 { 1 } else { 0 };
    let d: usize = if v >= 0x1000_0000 { 1 } else { 0 };
    let e: usize = if v >= 0x8_0000_0000 { 1 } else { 0 };
    let f: usize = if v >= 0x400_0000_0000 { 1 } else { 0 };
    let g: usize = if v >= 0x2_0000_0000_0000 { 1 } else { 0 };
    let h: usize = if v >= 0x100_0000_0000_0000 { 1 } else { 0 };
    let i: usize = if v >= 0x8000_0000_0000_0000 { 1 } else { 0 };
    1 + a + b + c + d + e + f + g + h + i
}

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
