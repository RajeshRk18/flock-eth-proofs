//! Nibble paths and the MPT "hex-prefix" (compact) path encoding.
//!
//! MPT keys are walked one **nibble** (4 bits) at a time. Extension and leaf
//! nodes store their partial path in *compact* form: a leading flag nibble
//! encodes (a) whether the node is a leaf (terminator) and (b) whether the
//! nibble count is odd, with one padding nibble inserted when it is even.
//!
//! ```text
//! flag nibble | meaning
//!     0x0     | extension, even number of path nibbles (+1 padding nibble = 0)
//!     0x1     | extension, odd  (the low nibble is the first path nibble)
//!     0x2     | leaf,      even (+1 padding nibble = 0)
//!     0x3     | leaf,      odd
//! ```

/// Split each byte into its high then low nibble.
pub fn bytes_to_nibbles(bytes: &[u8]) -> Vec<u8> {
    let mut n = Vec::with_capacity(bytes.len() * 2);
    for &b in bytes {
        n.push(b >> 4);
        n.push(b & 0x0f);
    }
    n
}

/// Encode a nibble path back into hex-prefix (compact) form — the exact inverse
/// of [`decode_compact`]. Used to reconstruct a leaf/extension node natively from
/// the (public) key so the reconstruction can be bound in-circuit.
pub fn encode_compact(nibbles: &[u8], is_leaf: bool) -> Vec<u8> {
    let odd = nibbles.len() % 2 == 1;
    // High nibble of byte 0: bit1 = leaf flag, bit0 = odd flag.
    let mut first: u8 = if is_leaf { 0x20 } else { 0x00 };
    let mut out = Vec::with_capacity(nibbles.len() / 2 + 1);
    let start = if odd {
        first |= 0x10 | (nibbles[0] & 0x0f);
        out.push(first);
        1
    } else {
        out.push(first);
        0
    };
    let mut i = start;
    while i < nibbles.len() {
        out.push((nibbles[i] << 4) | (nibbles[i + 1] & 0x0f));
        i += 2;
    }
    out
}

/// Decode a hex-prefix (compact) encoded path into `(path_nibbles, is_leaf)`.
pub fn decode_compact(compact: &[u8]) -> (Vec<u8>, bool) {
    let Some(&first) = compact.first() else {
        return (Vec::new(), false);
    };
    let flag = first >> 4;
    let is_leaf = flag & 0x2 != 0;
    let is_odd = flag & 0x1 != 0;

    let mut nibbles = Vec::new();
    if is_odd {
        nibbles.push(first & 0x0f);
    }
    for &b in &compact[1..] {
        nibbles.push(b >> 4);
        nibbles.push(b & 0x0f);
    }
    (nibbles, is_leaf)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_nibbles() {
        assert_eq!(bytes_to_nibbles(&[0xab, 0x0c]), vec![0xa, 0xb, 0x0, 0xc]);
    }

    #[test]
    fn compact_extension_even() {
        // 0x00 1234 -> [1,2,3,4], extension
        let (n, leaf) = decode_compact(&[0x00, 0x12, 0x34]);
        assert_eq!(n, vec![1, 2, 3, 4]);
        assert!(!leaf);
    }

    #[test]
    fn compact_extension_odd() {
        // 0x1 1 2345 -> [1,2,3,4,5], extension
        let (n, leaf) = decode_compact(&[0x11, 0x23, 0x45]);
        assert_eq!(n, vec![1, 2, 3, 4, 5]);
        assert!(!leaf);
    }

    #[test]
    fn compact_leaf_even() {
        // 0x20 0f1c -> [0,15,1,12], leaf
        let (n, leaf) = decode_compact(&[0x20, 0x0f, 0x1c]);
        assert_eq!(n, vec![0, 15, 1, 12]);
        assert!(leaf);
    }

    #[test]
    fn compact_leaf_odd() {
        // 0x3 f 1c b8 -> [15,1,12,11,8], leaf
        let (n, leaf) = decode_compact(&[0x3f, 0x1c, 0xb8]);
        assert_eq!(n, vec![15, 1, 12, 11, 8]);
        assert!(leaf);
    }

    #[test]
    fn compact_roundtrips() {
        for (bytes, is_leaf) in [
            (vec![0x00u8, 0x12, 0x34], false),
            (vec![0x11, 0x23, 0x45], false),
            (vec![0x20, 0x0f, 0x1c], true),
            (vec![0x3f, 0x1c, 0xb8], true),
            (vec![0x20], true),         // empty leaf suffix
            (vec![0x00], false),        // empty extension path
        ] {
            let (nibs, leaf) = decode_compact(&bytes);
            assert_eq!(encode_compact(&nibs, leaf), bytes, "roundtrip {bytes:?}");
            assert_eq!(leaf, is_leaf);
        }
    }
}
