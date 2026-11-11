//! Protobuf varint (LEB128) codec, plus zigzag mapping for signed values.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// The buffer ended before a byte with the high bit clear.
    Truncated,
    /// No terminating byte within 10 bytes.
    TooLong,
    /// The 10th byte carries bits beyond 64.
    Overflow,
}

/// Number of bytes `encode` writes for `v` (1..=10).
pub fn encoded_len(v: u64) -> usize {
    let mut n = 1;
    let mut x = v >> 7;
    while x != 0 {
        n += 1;
        x >>= 7;
    }
    n
}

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

/// Maps signed to unsigned so small magnitudes stay small: 0, -1, 1, -2 -> 0, 1, 2, 3.
pub fn zigzag_encode(n: i64) -> u64 {
    if n >= 0 {
        (n as u64).wrapping_mul(2)
    } else {
        ((n as u64) ^ u64::MAX).wrapping_mul(2).wrapping_add(1)
    }
}

/// Inverse of `zigzag_encode`.
pub fn zigzag_decode(n: u64) -> i64 {
    if n & 1 == 0 {
        (n >> 1) as i64
    } else {
        ((n >> 1) ^ u64::MAX) as i64
    }
}
