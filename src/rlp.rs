//! Minimal recursive RLP decoder — just enough for Merkle–Patricia trie nodes.
//!
//! We hand-roll this (rather than pull in a crate) on purpose: the in-circuit
//! version of an MPT verifier must reproduce these exact byte-level framing
//! rules, so keeping them explicit and unit-tested here *is* the reference spec
//! for the eventual Flock glue.
//!
//! RLP (Recursive Length Prefix) encodes two kinds of item:
//!   * a **byte string**, and
//!   * a **list** of items.
//!
//! The first byte selects the case and the length encoding:
//!
//!   * `0x00..=0x7f` — the byte is itself a 1-byte string.
//!   * `0x80..=0xb7` — short string, `len = first - 0x80` (0..=55).
//!   * `0xb8..=0xbf` — long string, next `first-0xb7` bytes are the length.
//!   * `0xc0..=0xf7` — short list, payload `len = first - 0xc0`.
//!   * `0xf8..=0xff` — long list, next `first-0xf7` bytes are the length.

use crate::error::{MptError, Result};

/// A decoded RLP item, borrowing from the input buffer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Rlp<'a> {
    /// An RLP byte string.
    Bytes(&'a [u8]),
    /// An RLP list of sub-items.
    List(Vec<Rlp<'a>>),
}

impl<'a> Rlp<'a> {
    /// Borrow the inner bytes, erroring if this is a list.
    pub fn as_bytes(&self) -> Result<&'a [u8]> {
        match self {
            Rlp::Bytes(b) => Ok(b),
            Rlp::List(_) => Err(MptError::Rlp("expected bytes, found list".into())),
        }
    }

    /// Consume into the inner list, erroring if this is a byte string.
    pub fn into_list(self) -> Result<Vec<Rlp<'a>>> {
        match self {
            Rlp::List(items) => Ok(items),
            Rlp::Bytes(_) => Err(MptError::Rlp("expected list, found bytes".into())),
        }
    }

    /// True for the empty byte string (`0x80`), used as the MPT "null" child.
    pub fn is_empty_bytes(&self) -> bool {
        matches!(self, Rlp::Bytes(b) if b.is_empty())
    }
}

/// RLP-encode a byte string. Mirrors the framing rules the decoder enforces, so
/// `decode(&encode_bytes(b)) == Rlp::Bytes(b)`.
pub fn encode_bytes(b: &[u8]) -> Vec<u8> {
    if b.len() == 1 && b[0] < 0x80 {
        return vec![b[0]];
    }
    let mut out = encode_len(b.len(), 0x80);
    out.extend_from_slice(b);
    out
}

/// RLP-encode a list whose `items` are already-encoded RLP items (concatenated
/// as the list payload). `decode(&encode_list(items)) == Rlp::List(...)`.
pub fn encode_list(items: &[Vec<u8>]) -> Vec<u8> {
    let payload_len: usize = items.iter().map(|i| i.len()).sum();
    let mut out = encode_len(payload_len, 0xc0);
    for it in items {
        out.extend_from_slice(it);
    }
    out
}

/// The length prefix for a string (`offset = 0x80`) or list (`offset = 0xc0`):
/// short form `offset+len` for `len <= 55`, else `offset+55+len_of_len` followed
/// by the big-endian minimal length. Matches [`read_len`]'s canonical rules.
fn encode_len(len: usize, offset: u8) -> Vec<u8> {
    if len <= 55 {
        return vec![offset + len as u8];
    }
    let be = len.to_be_bytes();
    let first = be.iter().position(|&x| x != 0).unwrap();
    let be = &be[first..];
    let mut out = vec![offset + 55 + be.len() as u8];
    out.extend_from_slice(be);
    out
}

/// Byte spans `(start, end)` of each top-level item of the RLP list `node`,
/// *including each item's own prefix*, relative to `node`'s start. Unlike
/// [`decode`], this exposes the framing offsets the in-circuit builder needs to
/// place an embedded (inlined) child.
pub fn list_item_spans(node: &[u8]) -> Result<Vec<(usize, usize)>> {
    let &first = node
        .first()
        .ok_or_else(|| MptError::Rlp("empty node".into()))?;
    let (payload_off, payload_len) = match first {
        0xc0..=0xf7 => (1usize, (first - 0xc0) as usize),
        0xf8..=0xff => {
            let lol = (first - 0xf7) as usize;
            let (len, _) = read_len(&node[1..], lol)?;
            (1 + lol, len)
        }
        _ => return Err(MptError::Rlp("node is not a list".into())),
    };
    let end = payload_off
        .checked_add(payload_len)
        .filter(|&e| e <= node.len())
        .ok_or_else(|| MptError::Rlp("list payload out of bounds".into()))?;
    let mut spans = Vec::new();
    let mut off = payload_off;
    while off < end {
        let il = item_len(&node[off..])?;
        let e = off
            .checked_add(il)
            .filter(|&e| e <= end)
            .ok_or_else(|| MptError::Rlp("item out of bounds".into()))?;
        spans.push((off, e));
        off = e;
    }
    Ok(spans)
}

/// Total byte length (prefix + payload) of the single RLP item at the front of
/// `input`.
fn item_len(input: &[u8]) -> Result<usize> {
    let &first = input
        .first()
        .ok_or_else(|| MptError::Rlp("unexpected end of input".into()))?;
    Ok(match first {
        0x00..=0x7f => 1,
        0x80..=0xb7 => 1 + (first - 0x80) as usize,
        0xb8..=0xbf => {
            let lol = (first - 0xb7) as usize;
            let (len, _) = read_len(&input[1..], lol)?;
            1 + lol + len
        }
        0xc0..=0xf7 => 1 + (first - 0xc0) as usize,
        0xf8..=0xff => {
            let lol = (first - 0xf7) as usize;
            let (len, _) = read_len(&input[1..], lol)?;
            1 + lol + len
        }
    })
}

/// Decode exactly one RLP item that spans the whole input (no trailing bytes).
pub fn decode(input: &[u8]) -> Result<Rlp<'_>> {
    let (item, rest) = decode_item(input)?;
    if !rest.is_empty() {
        return Err(MptError::Rlp(format!("{} trailing byte(s)", rest.len())));
    }
    Ok(item)
}

/// Decode one item from the front of `input`; return it and the remaining bytes.
fn decode_item(input: &[u8]) -> Result<(Rlp<'_>, &[u8])> {
    let &first = input
        .first()
        .ok_or_else(|| MptError::Rlp("unexpected end of input".into()))?;
    match first {
        0x00..=0x7f => Ok((Rlp::Bytes(&input[..1]), &input[1..])),
        0x80..=0xb7 => {
            let len = (first - 0x80) as usize;
            let body = &input[1..];
            let payload = body
                .get(..len)
                .ok_or_else(|| MptError::Rlp("short string out of bounds".into()))?;
            Ok((Rlp::Bytes(payload), &body[len..]))
        }
        0xb8..=0xbf => {
            let len_of_len = (first - 0xb7) as usize;
            let (len, body) = read_len(&input[1..], len_of_len)?;
            let payload = body
                .get(..len)
                .ok_or_else(|| MptError::Rlp("long string out of bounds".into()))?;
            Ok((Rlp::Bytes(payload), &body[len..]))
        }
        0xc0..=0xf7 => {
            let len = (first - 0xc0) as usize;
            let body = &input[1..];
            let payload = body
                .get(..len)
                .ok_or_else(|| MptError::Rlp("short list out of bounds".into()))?;
            Ok((Rlp::List(decode_list(payload)?), &body[len..]))
        }
        0xf8..=0xff => {
            let len_of_len = (first - 0xf7) as usize;
            let (len, body) = read_len(&input[1..], len_of_len)?;
            let payload = body
                .get(..len)
                .ok_or_else(|| MptError::Rlp("long list out of bounds".into()))?;
            Ok((Rlp::List(decode_list(payload)?), &body[len..]))
        }
    }
}

/// Read a big-endian length prefix of `len_of_len` bytes (rejecting a leading
/// zero, which would be a non-canonical encoding).
fn read_len(input: &[u8], len_of_len: usize) -> Result<(usize, &[u8])> {
    let bytes = input
        .get(..len_of_len)
        .ok_or_else(|| MptError::Rlp("length prefix out of bounds".into()))?;
    if bytes.first() == Some(&0) {
        return Err(MptError::Rlp("non-canonical length (leading zero)".into()));
    }
    let mut len = 0usize;
    for &b in bytes {
        len = (len << 8) | b as usize;
    }
    Ok((len, &input[len_of_len..]))
}

fn decode_list(mut payload: &[u8]) -> Result<Vec<Rlp<'_>>> {
    let mut items = Vec::new();
    while !payload.is_empty() {
        let (item, rest) = decode_item(payload)?;
        items.push(item);
        payload = rest;
    }
    Ok(items)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn single_byte() {
        assert_eq!(decode(&[0x00]).unwrap(), Rlp::Bytes(&[0x00]));
        assert_eq!(decode(&[0x0f]).unwrap(), Rlp::Bytes(&[0x0f]));
        assert_eq!(decode(&[0x7f]).unwrap(), Rlp::Bytes(&[0x7f]));
    }

    #[test]
    fn empty_string_and_list() {
        assert_eq!(decode(&[0x80]).unwrap(), Rlp::Bytes(&[]));
        assert_eq!(decode(&[0xc0]).unwrap(), Rlp::List(vec![]));
    }

    #[test]
    fn short_string_dog() {
        // rlp("dog") = 0x83 'd' 'o' 'g'
        assert_eq!(decode(b"\x83dog").unwrap(), Rlp::Bytes(b"dog"));
    }

    #[test]
    fn two_byte_int_1024() {
        // rlp(1024) = 0x82 0x04 0x00
        assert_eq!(decode(&[0x82, 0x04, 0x00]).unwrap(), Rlp::Bytes(&[0x04, 0x00]));
    }

    #[test]
    fn list_cat_dog() {
        // rlp(["cat","dog"]) = 0xc8 0x83 c a t 0x83 d o g
        let enc = [0xc8, 0x83, b'c', b'a', b't', 0x83, b'd', b'o', b'g'];
        assert_eq!(
            decode(&enc).unwrap(),
            Rlp::List(vec![Rlp::Bytes(b"cat"), Rlp::Bytes(b"dog")])
        );
    }

    #[test]
    fn long_string_56_bytes() {
        // 56-byte string crosses into the long-string form: 0xb8 0x38 <56 bytes>.
        let body = [0xABu8; 56];
        let mut enc = vec![0xb8, 0x38];
        enc.extend_from_slice(&body);
        assert_eq!(decode(&enc).unwrap(), Rlp::Bytes(&body));
    }

    #[test]
    fn rejects_trailing_and_truncation() {
        assert!(decode(&[0x80, 0x00]).is_err()); // trailing byte
        assert!(decode(&[0x83, b'd', b'o']).is_err()); // truncated string
        assert!(decode(&[0xb8, 0x00]).is_err()); // non-canonical length
    }

    #[test]
    fn encode_bytes_roundtrips() {
        for b in [
            vec![],
            vec![0x00],
            vec![0x7f],
            vec![0x80],
            b"dog".to_vec(),
            vec![0xABu8; 32],
            vec![0xCDu8; 56],  // crosses into long-string form
            vec![0xEFu8; 1024],
        ] {
            let enc = encode_bytes(&b);
            assert_eq!(decode(&enc).unwrap(), Rlp::Bytes(&b), "roundtrip {} bytes", b.len());
        }
    }

    #[test]
    fn encode_list_roundtrips() {
        // A leaf-shaped list: [ 30-byte compact path, 0xa0 ++ 32-byte value ].
        let compact = vec![0x20u8; 30];
        let mut value = vec![0xa0u8];
        value.extend_from_slice(&[0x11u8; 32]);
        let leaf = encode_list(&[encode_bytes(&compact), value.clone()]);
        assert_eq!(
            decode(&leaf).unwrap(),
            Rlp::List(vec![Rlp::Bytes(&compact), Rlp::Bytes(&[0x11u8; 32])]),
        );
    }
}
