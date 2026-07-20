//! In-circuit RLP **item scanner** for branch-node payloads — the Flock-native
//! alternative to halo2's RLC-based RLP parsing.
//!
//! ## Why no RLC (the Flock approach)
//!
//! halo2 circuits compress a variable-length node into one field element (an RLC)
//! because (a) their keccak is a *lookup table* needing a single-cell key, and
//! (b) they extract fields at *data-dependent offsets*. In Flock **neither holds**:
//! keccak is built inline, so a node's bytes already sit at *fixed bit positions*
//! in the message we hash — there is no lookup key to form — and we can carry a
//! **per-byte parse state** and transition it with **local** (adjacent-position)
//! constraints, selecting the on-path item with a **per-position mask** (compare a
//! per-byte item index to the *public* key nibble) rather than a dynamic read.
//!
//! And because the keccak chain already forces every node's bytes equal to the
//! real trie node (collision resistance), the scan never has to *reject* malformed
//! RLP — it only has to *locate* the on-path child correctly on real bytes.
//!
//! ## The scan
//!
//! Sweeping the payload left to right, each byte carries:
//!   * `rem`   — payload bytes still owed by the current item (6 bits, ≤ 32); when
//!     it reaches 0 the next byte begins a new item.
//!   * `count` — how many items have started so far (5 bits); item `i` is the bytes
//!     with `count == i+1`.
//! Transitions read only the current byte and the previous byte's state, so every
//! constraint is local. Item `i`'s on-path payload (a 32-byte child hash) is then
//! `count == i+1` AND `not is_start`; the `0xa0` prefix sets `rem = 32` and the 32
//! payload bytes then carry `rem = 31…0`, so the child-hash byte index is
//! `31 - rem`.
//!
//! This v1 handles the common branch payload (empty `0x80` / 32-byte-hash `0xa0`
//! items); generic length forms and extension/leaf nodes are follow-ups.

use crate::circuit::{Circuit, Lin};

/// Per-payload-byte scan wires. Index `p` is payload byte `p` (byte
/// `payload_start + p` of the node).
pub struct ScanWires {
    /// 1 iff byte `p` is the prefix (first byte) of an item.
    pub is_start: Vec<Lin>,
    /// `count` after byte `p` (5 bits, LSB-first): items started through `p`.
    pub count: Vec<Vec<Lin>>,
    /// `rem` after byte `p` (6 bits, LSB-first): payload bytes still owed.
    pub rem: Vec<Vec<Lin>>,
}

// --- small boolean-integer helpers (LSB-first bit vectors) ---

fn const_bits(val: u32, n: usize) -> Vec<Lin> {
    (0..n)
        .map(|i| if (val >> i) & 1 == 1 { Circuit::one() } else { Circuit::zero() })
        .collect()
}

/// 1 iff all bits are 0.
fn is_zero(c: &mut Circuit, bits: &[Lin]) -> Lin {
    let mut z = Circuit::one();
    for b in bits {
        let nb = c.not(b);
        z = c.and(&z, &nb);
    }
    z
}

/// `bits - 1` (caller guarantees `bits > 0`, so no underflow), N-bit.
fn dec(c: &mut Circuit, bits: &[Lin]) -> Vec<Lin> {
    let mut borrow = Circuit::one();
    let mut out = Vec::with_capacity(bits.len());
    for b in bits {
        out.push(c.xor(b, &borrow));
        let nb = c.not(b);
        borrow = c.and(&nb, &borrow);
    }
    out
}

/// `bits + s` where `s ∈ {0,1}`, N-bit (caller guarantees no overflow).
fn inc_by(c: &mut Circuit, bits: &[Lin], s: &Lin) -> Vec<Lin> {
    let mut carry = s.clone();
    let mut out = Vec::with_capacity(bits.len());
    for b in bits {
        out.push(c.xor(b, &carry));
        carry = c.and(b, &carry);
    }
    out
}

/// Per-bit select: `s ? a : b`.
fn mux(c: &mut Circuit, s: &Lin, a: &[Lin], b: &[Lin]) -> Vec<Lin> {
    a.iter()
        .zip(b)
        .map(|(ai, bi)| {
            let d = c.xor(ai, bi);
            let sd = c.and(s, &d);
            c.xor(bi, &sd)
        })
        .collect()
}

/// 1 iff `bits == val` (constant).
fn eq_const(c: &mut Circuit, bits: &[Lin], val: u32) -> Lin {
    let mut e = Circuit::one();
    for (i, b) in bits.iter().enumerate() {
        let term = if (val >> i) & 1 == 1 { b.clone() } else { c.not(b) };
        e = c.and(&e, &term);
    }
    e
}

fn commit_bits(c: &mut Circuit, bits: &[Lin]) -> Vec<Lin> {
    bits.iter().map(|b| c.commit(b)).collect()
}

/// Scan a branch payload of `payload_len` bytes starting at bit position
/// `8*payload_start`. `byte_bits[8*i + j]` is bit `j` (LSB) of node byte `i`.
///
/// v1: item prefixes are `0x80` (empty) or `0xa0` (32-byte hash). A hash item
/// owes 32 payload bytes; an empty item owes 0.
pub fn scan_branch(
    c: &mut Circuit,
    byte_bits: &[Lin],
    payload_start: usize,
    payload_len: usize,
) -> ScanWires {
    let mut is_start = Vec::with_capacity(payload_len);
    let mut counts = Vec::with_capacity(payload_len);
    let mut rems = Vec::with_capacity(payload_len);

    let mut prev_rem = const_bits(0, 6);
    let mut prev_count = const_bits(0, 5);

    for p in 0..payload_len {
        let byte: Vec<Lin> = (0..8)
            .map(|j| byte_bits[8 * (payload_start + p) + j].clone())
            .collect();

        // Starting a new item iff nothing is owed from the previous one.
        let start = is_zero(c, &prev_rem);
        // 0xa0 ⇒ a 32-byte-hash item (else 0x80 empty).
        let is_a0 = eq_const(c, &byte, 0xa0);
        let hash_start = c.and(&start, &is_a0);

        // rem := start ? (hash ? 32 : 0) : prev_rem - 1.
        let mut rem_start = const_bits(0, 6);
        rem_start[5] = hash_start.clone(); // 32 = 1<<5
        let rem_cont = dec(c, &prev_rem);
        let rem = mux(c, &start, &rem_start, &rem_cont);
        let rem = commit_bits(c, &rem);

        // count := prev_count + start.
        let count = inc_by(c, &prev_count, &start);
        let count = commit_bits(c, &count);

        is_start.push(start);
        counts.push(count.clone());
        rems.push(rem.clone());
        prev_rem = rem;
        prev_count = count;
    }

    ScanWires { is_start, count: counts, rem: rems }
}

impl ScanWires {
    /// Per-payload-byte mask: 1 iff byte `p` is a *payload* byte of item `nibble`
    /// (i.e. one of that child hash's 32 bytes, excluding the `0xa0` prefix).
    pub fn on_path_child(&self, c: &mut Circuit, nibble: usize) -> Vec<Lin> {
        (0..self.is_start.len())
            .map(|p| {
                let in_item = eq_const(c, &self.count[p], nibble as u32 + 1);
                let not_prefix = c.not(&self.is_start[p]);
                c.and(&in_item, &not_prefix)
            })
            .collect()
    }
}

/// Payload byte offset of a branch node's items (skip the outer list header).
pub fn branch_payload_start(node: &[u8]) -> usize {
    match node[0] {
        0xc0..=0xf7 => 1,
        0xf8..=0xff => 1 + (node[0] - 0xf7) as usize,
        _ => panic!("not a list node"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak256;
    use crate::rlp::{self, list_item_spans};
    use eth_trie::{EthTrie, MemoryDB, Trie};
    use std::sync::Arc;

    fn read_int(bits: &[Lin], val: &[bool]) -> u32 {
        bits.iter()
            .enumerate()
            .fold(0u32, |acc, (i, b)| acc | ((Circuit::read(b, val) as u32) << i))
    }

    /// A root branch node from a small storage trie (mixed empty + hash slots).
    fn branch_node() -> Vec<u8> {
        let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
        for s in 0u32..8 {
            let mut slot = [0u8; 32];
            slot[28..32].copy_from_slice(&s.to_be_bytes());
            trie.insert(&keccak256(&slot), &rlp::encode_bytes(&[(s as u8) | 1; 32])).unwrap();
        }
        trie.root_hash().unwrap();
        // The root node itself.
        let any = {
            let mut slot = [0u8; 32];
            slot[31] = 0;
            keccak256(&slot)
        };
        trie.get_proof(&any).unwrap()[0].clone()
    }

    #[test]
    fn scan_matches_native_item_boundaries() {
        let node = branch_node();
        let items = rlp::decode(&node).unwrap().into_list().unwrap();
        assert_eq!(items.len(), 17, "root should be a branch");
        let spans = list_item_spans(&node).unwrap();
        let payload_start = branch_payload_start(&node);
        let payload_len = node.len() - payload_start;

        // Build the scan over witnessed node bytes.
        let mut c = Circuit::new();
        let byte_bits: Vec<Lin> = (0..node.len() * 8).map(|_| c.input()).collect();
        let scan = scan_branch(&mut c, &byte_bits, payload_start, payload_len);

        // Pick the first 32-byte-hash slot as the "on-path" child.
        let nibble = (0..17)
            .find(|&i| spans[i].1 - spans[i].0 == 33)
            .expect("some hash child");
        let mask = scan.on_path_child(&mut c, nibble);

        let low = c.build();
        let in_bits: Vec<bool> = node
            .iter()
            .flat_map(|&b| (0..8).map(move |j| (b >> j) & 1 == 1))
            .collect();
        let val = c.eval(&in_bits, low.k);

        // Ground-truth item index / start for every payload byte.
        let item_of = |pos: usize| spans.iter().position(|&(s, e)| pos >= s && pos < e).unwrap();
        for p in 0..payload_len {
            let pos = payload_start + p;
            let idx = item_of(pos);
            assert_eq!(
                Circuit::read(&scan.is_start[p], &val),
                pos == spans[idx].0,
                "is_start payload byte {p}"
            );
            assert_eq!(read_int(&scan.count[p], &val), idx as u32 + 1, "count payload byte {p}");
        }

        // The mask selects exactly item #nibble's 32 hash bytes, and `rem` aligns
        // them: child byte index = 32 - rem. Reconstruct and compare to the node.
        let (hs, he) = spans[nibble];
        let real_hash = &node[hs + 1..he]; // skip the 0xa0 prefix
        let mut got = [0u8; 32];
        let mut selected = 0;
        for p in 0..payload_len {
            if Circuit::read(&mask[p], &val) {
                selected += 1;
                let rem = read_int(&scan.rem[p], &val);
                let child_idx = 31 - rem as usize; // hash payload bytes carry rem 31…0
                got[child_idx] = node[payload_start + p];
            }
        }
        assert_eq!(selected, 32, "mask selects the 32 hash bytes");
        assert_eq!(&got[..], real_hash, "reconstructed on-path child hash");

        assert!(low.r1cs.satisfies(&c.witness(&in_bits, &low)), "scan R1CS satisfied");
    }
}
