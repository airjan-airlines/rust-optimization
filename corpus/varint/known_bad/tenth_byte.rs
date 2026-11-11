//! BUG: the 10th-byte check uses `>=` instead of `>`, so the legal final byte 0x01 (every
//! value >= 2^63) is reported as Overflow. Needs 9 continuation bytes followed by exactly
//! 0x01: random testing almost never builds that. Expected catcher: Kani.

pub fn encoded_len(v: u64) -> usize {
    let bits = 64 - (v | 1).leading_zeros();
    ((bits + 6) / 7) as usize
}

pub fn encode(v: u64, out: &mut [u8; 10]) -> usize {
    if v < 0x80 {
        out[0] = v as u8;
        return 1;
    }
    let mut x = v;
    let mut i = 0;
    while x >= 0x80 {
        out[i] = (x as u8) | 0x80;
        x >>= 7;
        i += 1;
    }
    out[i] = x as u8;
    i + 1
}

pub fn decode(buf: &[u8]) -> Result<(u64, usize), DecodeError> {
    let b0 = match buf.first() {
        Some(&b) => b,
        None => return Err(DecodeError::Truncated),
    };
    if b0 < 0x80 {
        return Ok((b0 as u64, 1));
    }
    if buf.len() >= 2 && buf[1] < 0x80 {
        return Ok((((b0 & 0x7f) as u64) | ((buf[1] as u64) << 7), 2));
    }
    let mut result = (b0 & 0x7f) as u64;
    let n = if buf.len() < 10 { buf.len() } else { 10 };
    let mut i = 1;
    while i < n {
        let b = buf[i];
        if i == 9 {
            if b & 0x80 != 0 {
                return Err(DecodeError::TooLong);
            }
            if b >= 0x01 {
                return Err(DecodeError::Overflow);
            }
        }
        result |= ((b & 0x7f) as u64) << (7 * i);
        if b < 0x80 {
            return Ok((result, i + 1));
        }
        i += 1;
    }
    if n < 10 { Err(DecodeError::Truncated) } else { Err(DecodeError::TooLong) }
}

pub fn zigzag_encode(n: i64) -> u64 {
    ((n as u64) << 1) ^ ((n >> 63) as u64)
}

pub fn zigzag_decode(n: u64) -> i64 {
    ((n >> 1) as i64) ^ (-((n & 1) as i64))
}
