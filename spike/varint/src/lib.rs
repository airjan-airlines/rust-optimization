//! Phase 0 spike: hand-written miter harnesses for the varint codec.
pub mod types {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum DecodeError { Truncated, TooLong, Overflow }
}

pub mod reference {
    use crate::types::*;

    pub fn decode(buf: &[u8]) -> Result<(u64, usize), DecodeError> {
        let mut result: u64 = 0;
        let mut i: usize = 0;
        while i < 10 {
            if i >= buf.len() { return Err(DecodeError::Truncated); }
            let b = buf[i];
            if i == 9 {
                if b & 0x80 != 0 { return Err(DecodeError::TooLong); }
                if b > 0x01 { return Err(DecodeError::Overflow); }
            }
            result |= ((b & 0x7f) as u64) << (7 * i);
            if b & 0x80 == 0 { return Ok((result, i + 1)); }
            i += 1;
        }
        Err(DecodeError::TooLong)
    }
}

/// Faster: 1- and 2-byte fast paths, then an unchecked-shape loop.
pub mod good {
    use crate::types::*;

    pub fn decode(buf: &[u8]) -> Result<(u64, usize), DecodeError> {
        let b0 = match buf.first() { Some(&b) => b, None => return Err(DecodeError::Truncated) };
        if b0 < 0x80 { return Ok((b0 as u64, 1)); }
        if buf.len() >= 2 && buf[1] < 0x80 {
            return Ok((((b0 & 0x7f) as u64) | ((buf[1] as u64) << 7), 2));
        }
        let mut result = (b0 & 0x7f) as u64;
        let n = if buf.len() < 10 { buf.len() } else { 10 };
        let mut i = 1;
        while i < n {
            let b = buf[i];
            if i == 9 {
                if b & 0x80 != 0 { return Err(DecodeError::TooLong); }
                if b > 0x01 { return Err(DecodeError::Overflow); }
            }
            result |= ((b & 0x7f) as u64) << (7 * i);
            if b < 0x80 { return Ok((result, i + 1)); }
            i += 1;
        }
        if n < 10 { Err(DecodeError::Truncated) } else { Err(DecodeError::TooLong) }
    }
}

/// BUG: forgets the 10th-byte overflow check (accepts 0x02..=0x7f as byte 10).
pub mod bad {
    use crate::types::*;

    pub fn decode(buf: &[u8]) -> Result<(u64, usize), DecodeError> {
        let mut result: u64 = 0;
        let mut i = 0;
        while i < 10 {
            if i >= buf.len() { return Err(DecodeError::Truncated); }
            let b = buf[i];
            result |= ((b & 0x7f) as u64) << (7 * i);
            if b & 0x80 == 0 { return Ok((result, i + 1)); }
            i += 1;
        }
        Err(DecodeError::TooLong)
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    #[kani::unwind(12)]
    #[kani::solver(cadical)]
    fn sanity_decode() {
        let buf_buf: [u8; 11] = kani::any();
        let buf_len: usize = kani::any();
        kani::assume(buf_len <= 11);
        let buf = &buf_buf[..buf_len];
        kani::cover!(true, "inputs reachable");
        let _ = reference::decode(buf);
    }

    #[kani::proof]
    #[kani::unwind(12)]
    #[kani::solver(cadical)]
    fn equiv_decode_good() {
        let buf_buf: [u8; 11] = kani::any();
        let buf_len: usize = kani::any();
        kani::assume(buf_len <= 11);
        let buf = &buf_buf[..buf_len];
        kani::cover!(true, "inputs reachable");
        assert_eq!(reference::decode(buf), good::decode(buf));
    }

    #[kani::proof]
    #[kani::unwind(12)]
    #[kani::solver(cadical)]
    fn equiv_decode_bad() {
        let buf_buf: [u8; 11] = kani::any();
        let buf_len: usize = kani::any();
        kani::assume(buf_len <= 11);
        let buf = &buf_buf[..buf_len];
        kani::cover!(true, "inputs reachable");
        assert_eq!(reference::decode(buf), bad::decode(buf));
    }
}
