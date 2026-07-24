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
//!
//! Transitions read only the current byte and the previous byte's state, so every
//! constraint is local. Item `i`'s on-path payload (a 32-byte child hash) is then
//! `count == i+1` AND `not is_start`; the `0xa0` prefix sets `rem = 32` and the 32
//! payload bytes then carry `rem = 31…0`, so the child-hash byte index is
//! `31 - rem`.
//!
//! The scan handles all short-form branch items — empty (`0x80`), 32-byte hash
//! (`0xa0`), inlined string/list children (`0x8x`/`0xcx`), and single bytes — via
//! the uniform rule "a starting item owes `bit7 ? (byte & 0x3f) : 0` payload
//! bytes." Long-form prefixes (`0xb8+`/`0xf8+`) never appear as branch children
//! (children are ≤ 32 bytes).

use crate::circuit::{Circuit, Lin};
use crate::keccak_circuit::ge_const;

/// `a OR b`.
fn or(c: &mut Circuit, a: &Lin, b: &Lin) -> Lin {
    let ab = c.and(a, b);
    c.xor(&c.xor(a, b), &ab)
}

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

        // Payload bytes a *starting* item owes: for a short-form RLP prefix that is
        // `bit7 ? (byte & 0x3f) : 0` — empty `0x80`→0, hash `0xa0`→32, inlined
        // string/list `0x8x/0xcx+len`→len, single byte `<0x80`→0.
        let b7 = &byte[7];
        let rem_start: Vec<Lin> = (0..6).map(|t| c.and(b7, &byte[t])).collect();
        // rem := start ? rem_start : prev_rem - 1.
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

/// Select `vals[idx]` by the LSB-first `idx_bits` (`vals.len() == 2^idx_bits.len()`),
/// a balanced MUX tree. Each value is a bit-vector of equal length.
fn select(c: &mut Circuit, vals: &[Vec<Lin>], idx_bits: &[Lin]) -> Vec<Lin> {
    let mut layer = vals.to_vec();
    for bit in idx_bits {
        let half = layer.len() / 2;
        layer = (0..half).map(|k| mux(c, bit, &layer[2 * k + 1], &layer[2 * k])).collect();
    }
    layer.into_iter().next().unwrap()
}

/// Build the Keccak message for a branch node whose on-path child (item `nibble`)
/// is wired to `child` (a 32-byte digest, byte-major, each entry 8 LSB-first bits).
/// Non-child bytes pass through from the witness `nb`. The child bytes are placed
/// by the scan mask and aligned by `rem` — no data-dependent offset.
///
/// **Soundness (constructive).** The mask alone would silently vanish when the
/// on-path item is not a present 32-byte hash (an empty `0x80` slot, a mislabeled
/// node kind, or a nibble that lands in the zero-padding), leaving the child/leaf
/// digest unwired and the value unconstrained. Two constructive requirements close
/// that: (1) the on-path item's prefix byte is **pinned to `0xa0`**, so a non-hash
/// prefix flips the hashed message and breaks the chain; (2) a **found-within-`L`**
/// penalty XORs `¬found` into the first payload byte, so if the on-path prefix never
/// appears inside the real node `[0, L)` the hash also breaks. `len_bits` is the
/// node's real length `L` (witness), which bounds the real region.
#[allow(clippy::too_many_arguments)] // wiring primitive: each arg is load-bearing
pub fn wire_child_message(
    c: &mut Circuit,
    nb: &[Lin],
    scan: &ScanWires,
    payload_start: usize,
    node_len: usize,
    nibble: usize,
    child: &[Vec<Lin>],
    len_bits: &[Lin],
) -> Vec<Lin> {
    assert_eq!(child.len(), 32);
    let n = scan.is_start.len();
    let child_mask = scan.on_path_child(c, nibble);

    // On-path item prefix positions, restricted to the real node [0, L); `found`
    // is true iff such a prefix exists inside the real bytes.
    let mut prefix_mask = Vec::with_capacity(n);
    let mut found = Circuit::zero();
    for p in 0..n {
        let in_item = eq_const(c, &scan.count[p], nibble as u32 + 1);
        let pm = c.and(&in_item, &scan.is_start[p]);
        let within = ge_const(c, len_bits, payload_start + p + 1); // (payload_start+p) < L
        let pm = c.and(&pm, &within);
        found = or(c, &found, &pm);
        prefix_mask.push(pm);
    }
    let not_found = c.not(&found);

    let mut msg = Vec::with_capacity(node_len * 8);
    for q in 0..node_len {
        if q < payload_start {
            msg.extend((0..8).map(|j| nb[8 * q + j].clone()));
            continue;
        }
        let p = q - payload_start;
        let idx_bits: Vec<Lin> = (0..5).map(|t| c.not(&scan.rem[p][t])).collect();
        let cd_at = select(c, child, &idx_bits);
        for j in 0..8 {
            let base = nb[8 * q + j].clone();
            // child wiring: base ⊕ (child_mask ∧ (cd_at ⊕ base))
            let d = c.xor(&cd_at[j], &base);
            let sd = c.and(&child_mask[p], &d);
            let mut m = c.xor(&base, &sd);
            // pin the on-path prefix to 0xa0
            let a0 = if (0xa0 >> j) & 1 == 1 { Circuit::one() } else { Circuit::zero() };
            let pd = c.xor(&a0, &m);
            let psd = c.and(&prefix_mask[p], &pd);
            m = c.xor(&m, &psd);
            // found-within-L penalty on the first payload byte, bit 0
            if p == 0 && j == 0 {
                m = c.xor(&m, &not_found);
            }
            msg.push(m);
        }
    }
    msg
}

/// A 32-byte value as 32 constant 8-bit (LSB-first) bit-vectors.
pub fn const_bytes(bytes: &[u8; 32]) -> Vec<Vec<Lin>> {
    bytes.iter().map(|&b| const_bits(b as u32, 8)).collect()
}

/// Build the Keccak message for a branch node whose on-path item (`#nibble`) is an
/// **inlined leaf** — pinned to the public `leaf` bytes (a function of key+value)
/// rather than a wired hash. The whole item (its `0xc…` prefix included) is
/// selected by `count == nibble+1` and aligned by `rem`: within an item of `L`
/// bytes the byte index is `(L-1) - rem`, so `leaf[(L-1) - rem]` is pinned at each
/// masked position. Non-item bytes pass through from the witness `nb`.
///
/// Same constructive hardening as [`wire_child_message`]: the item is restricted
/// to the real node `[0, L)`, its **prefix is pinned to `leaf[0]`** (the rem-based
/// alignment alone would mis-place it for a short/empty item), and a
/// found-within-`L` penalty breaks the hash if the on-path prefix is absent.
#[allow(clippy::too_many_arguments)] // wiring primitive: each arg is load-bearing
pub fn wire_inlined_leaf_message(
    c: &mut Circuit,
    nb: &[Lin],
    scan: &ScanWires,
    payload_start: usize,
    node_len: usize,
    nibble: usize,
    leaf: &[u8],
    len_bits: &[Lin],
) -> Vec<Lin> {
    let l = leaf.len();
    // reversed[r] = leaf[(L-1) - r], padded to 64 (rem is 6 bits).
    let reversed: Vec<Vec<Lin>> = (0..64)
        .map(|r| if r < l { const_bits(leaf[l - 1 - r] as u32, 8) } else { const_bits(0, 8) })
        .collect();
    let leaf0 = const_bits(leaf[0] as u32, 8); // the item's expected prefix byte

    let n = scan.is_start.len();
    let mut in_item = Vec::with_capacity(n);
    let mut prefix_mask = Vec::with_capacity(n);
    let mut found = Circuit::zero();
    for p in 0..n {
        let eq = eq_const(c, &scan.count[p], nibble as u32 + 1);
        let within = ge_const(c, len_bits, payload_start + p + 1);
        let ii = c.and(&eq, &within);
        let pm = c.and(&ii, &scan.is_start[p]);
        found = or(c, &found, &pm);
        in_item.push(ii);
        prefix_mask.push(pm);
    }
    let not_found = c.not(&found);

    let mut msg = Vec::with_capacity(node_len * 8);
    for q in 0..node_len {
        if q < payload_start {
            msg.extend((0..8).map(|j| nb[8 * q + j].clone()));
            continue;
        }
        let p = q - payload_start;
        let leaf_at = select(c, &reversed, &scan.rem[p]);
        for j in 0..8 {
            let base = nb[8 * q + j].clone();
            let d = c.xor(&leaf_at[j], &base);
            let sd = c.and(&in_item[p], &d);
            let mut m = c.xor(&base, &sd);
            // pin the item's prefix to leaf[0] (overrides the rem alignment there)
            let pd = c.xor(&leaf0[j], &m);
            let psd = c.and(&prefix_mask[p], &pd);
            m = c.xor(&m, &psd);
            if p == 0 && j == 0 {
                m = c.xor(&m, &not_found);
            }
            msg.push(m);
        }
    }
    msg
}

/// Add a small constant `k` to an LSB-first bit-vector, returning `out_width` bits.
fn add_const(c: &mut Circuit, bits: &[Lin], k: usize, out_width: usize) -> Vec<Lin> {
    let mut out = Vec::with_capacity(out_width);
    let mut carry = Circuit::zero();
    for i in 0..out_width {
        let bi = if i < bits.len() { bits[i].clone() } else { Circuit::zero() };
        let bc = c.xor(&bi, &carry);
        if (k >> i) & 1 == 1 {
            out.push(c.not(&bc)); // sum = bi ⊕ carry ⊕ 1
            let bac = c.and(&bi, &carry);
            carry = c.xor(&bc, &bac); // carry = bi ∨ carry
        } else {
            out.push(bc); // sum = bi ⊕ carry
            carry = c.and(&bi, &carry); // carry = bi ∧ carry
        }
    }
    out
}

/// Parse a node's total byte length **in-circuit** from its long-form list header
/// (`0xf8`/`0xf9`, i.e. `payload_start ∈ {2,3}`): `L = payload_start + big-endian
/// length bytes`. This lets the node be hashed by [`crate::keccak_circuit::keccak256_var`]
/// without the length ever being public. Returns 18 LSB-first bits.
pub fn parse_node_len(c: &mut Circuit, nb: &[Lin], payload_start: usize) -> Vec<Lin> {
    let lol = payload_start - 1; // length-of-length bytes (1 or 2)
    // payload length, LSB-first: the LSB byte is the last header length byte.
    let plen_bits: Vec<Lin> = (0..8 * lol)
        .map(|t| {
            let pos = payload_start - 1 - t / 8;
            nb[8 * pos + (t % 8)].clone()
        })
        .collect();
    add_const(c, &plen_bits, payload_start, 8 * lol + 2)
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

    #[test]
    fn scan_handles_inlined_sibling() {
        // A branch with an on-path hash at slot 0 and an inlined (<32-byte) list
        // sibling at slot 3 — exercises the generalized length rule.
        let hash = keccak256(b"on-path-child");
        let mut items: Vec<Vec<u8>> = (0..17).map(|_| vec![0x80u8]).collect();
        items[0] = rlp::encode_bytes(&hash);
        items[3] = rlp::encode_list(&[vec![0x01], vec![0x02, 0x03]]); // inlined list
        let node = rlp::encode_list(&items);
        let spans = list_item_spans(&node).unwrap();
        let payload_start = branch_payload_start(&node);
        let payload_len = node.len() - payload_start;

        let mut c = Circuit::new();
        let nb: Vec<Lin> = (0..node.len() * 8).map(|_| c.input()).collect();
        let scan = scan_branch(&mut c, &nb, payload_start, payload_len);
        let mask = scan.on_path_child(&mut c, 0); // slot 0 is the hash

        let low = c.build();
        let in_bits: Vec<bool> = node
            .iter()
            .flat_map(|&b| (0..8).map(move |j| (b >> j) & 1 == 1))
            .collect();
        let val = c.eval(&in_bits, low.k);

        let item_of = |pos: usize| spans.iter().position(|&(s, e)| pos >= s && pos < e).unwrap();
        for p in 0..payload_len {
            let pos = payload_start + p;
            let idx = item_of(pos);
            assert_eq!(Circuit::read(&scan.is_start[p], &val), pos == spans[idx].0, "is_start {p}");
            assert_eq!(read_int(&scan.count[p], &val), idx as u32 + 1, "count {p}");
        }
        // Item 0's 32 hash bytes are still cleanly extracted past the inlined sibling.
        let mut got = [0u8; 32];
        for p in 0..payload_len {
            if Circuit::read(&mask[p], &val) {
                let idx = 31 - read_int(&scan.rem[p], &val) as usize;
                got[idx] = node[payload_start + p];
            }
        }
        assert_eq!(got, hash, "on-path hash past an inlined sibling");
        assert!(low.r1cs.satisfies(&c.witness(&in_bits, &low)));
    }

    #[test]
    fn mask_driven_child_wiring_places_child_exactly() {
        let node = branch_node();
        let spans = list_item_spans(&node).unwrap();
        let payload_start = branch_payload_start(&node);
        let payload_len = node.len() - payload_start;
        let nibble = (0..17).find(|&i| spans[i].1 - spans[i].0 == 33).unwrap();

        let mut c = Circuit::new();
        let nb: Vec<Lin> = (0..node.len() * 8).map(|_| c.input()).collect();
        let scan = scan_branch(&mut c, &nb, payload_start, payload_len);

        // Distinct child [0,1,…,31] so both position AND order are validated.
        let child_bytes: [u8; 32] = std::array::from_fn(|b| b as u8);
        let child = const_bytes(&child_bytes);
        let len_bits = const_bits(node.len() as u32, 18);
        let msg =
            wire_child_message(&mut c, &nb, &scan, payload_start, node.len(), nibble, &child, &len_bits);

        let low = c.build();
        let in_bits: Vec<bool> = node
            .iter()
            .flat_map(|&b| (0..8).map(move |j| (b >> j) & 1 == 1))
            .collect();
        let val = c.eval(&in_bits, low.k);

        // Expected message = node with item #nibble's 32 hash bytes replaced by 0..31.
        let (hs, _he) = spans[nibble];
        let mut expected = node.clone();
        expected[hs + 1..hs + 33].copy_from_slice(&child_bytes);
        for q in 0..node.len() {
            for j in 0..8 {
                assert_eq!(
                    Circuit::read(&msg[8 * q + j], &val),
                    (expected[q] >> j) & 1 == 1,
                    "message byte {q} bit {j}"
                );
            }
        }
        assert!(low.r1cs.satisfies(&c.witness(&in_bits, &low)), "wiring R1CS satisfied");
    }
}
