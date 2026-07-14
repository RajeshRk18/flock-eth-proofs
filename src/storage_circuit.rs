//! In-circuit Ethereum **storage proof** statement (2-node: branch root -> leaf).
//!
//! Public: `(storage_root, slot, value)` and the root branch's *occupancy
//! template* (which child slots are present — a privacy leak, NOT a soundness
//! compromise). Private witness: the sibling child hashes.
//!
//! The verifier computes `leaf = rlp([compact(keccak(slot)[1..]), rlp(value)])`
//! and `leaf_hash = keccak256(leaf)` natively — these are public functions of the
//! public inputs. The circuit then holds the root node as: framing + `leaf_hash`
//! (at the branch child `keccak(slot)[0]`) as CONSTANTS, sibling hashes as free
//! inputs, and computes `keccak256(root_node)` in-circuit. Binding that digest to
//! the public `storage_root` (see [`crate::flock_storage`]) closes the proof:
//! by collision resistance the sibling witness is forced to the real values, so
//! the real trie genuinely maps `slot -> value` under `storage_root`.

use crate::circuit::{Circuit, Lin};
use crate::keccak_circuit::keccak256_full;
use crate::nibbles::bytes_to_nibbles;

/// A built storage-statement circuit.
pub struct StorageCircuit {
    pub circuit: Circuit,
    /// The 256 in-circuit digest wires (`keccak256(root_node)`), byte-major
    /// (index `8*byte + bit`), copied to a 128-aligned contiguous region so they
    /// occupy exactly 2 packed witness words for direct binding.
    pub digest: Vec<Lin>,
    /// Packed-word index of the first digest word (the second is `+1`). The two
    /// words hold digest bytes `0..16` and `16..32` respectively.
    pub digest_word0: usize,
    /// Root node length in bytes (message length for the sponge).
    pub root_len: usize,
    /// (byte, bit) positions of the free sibling-hash input wires, in the order
    /// they were allocated — used to fill the witness with the real siblings.
    pub input_positions: Vec<(usize, usize)>,
}

/// Byte ranges (start, end) of each present 32-byte child hash in a branch node,
/// paired with the child index, by walking the RLP framing.
fn branch_child_hash_ranges(root_node: &[u8]) -> Vec<(usize, (usize, usize))> {
    // header: 0xf7< short list ; 0xf8/0xf9 long list with 1/2 length bytes.
    let mut off = match root_node[0] {
        0xc0..=0xf7 => 1,
        0xf8 => 2,
        0xf9 => 3,
        _ => panic!("root is not a branch list"),
    };
    let mut ranges = Vec::new();
    for child in 0..17 {
        let tag = root_node[off];
        match tag {
            0x80 => off += 1,                     // empty
            0xa0 => {
                ranges.push((child, (off + 1, off + 33)));
                off += 33; // 32-byte hash
            }
            0x00..=0x7f => off += 1,              // single byte (value slot)
            0x81..=0x9f => off += 1 + (tag - 0x80) as usize, // short string (inline/value)
            _ => panic!("unexpected branch child tag 0x{tag:02x} at child {child}"),
        }
    }
    ranges
}

/// Build the 2-node storage circuit. `root_node` is the real branch node bytes;
/// `slot` selects the child (`keccak(slot)[0]`); `leaf_hash` is pinned there.
pub fn build_2node(root_node: &[u8], key: &[u8; 32], leaf_hash: &[u8; 32]) -> StorageCircuit {
    let child_idx = (bytes_to_nibbles(key))[0] as usize;
    let ranges = branch_child_hash_ranges(root_node);
    let our = ranges
        .iter()
        .find(|(c, _)| *c == child_idx)
        .unwrap_or_else(|| panic!("child {child_idx} is not a hash in this branch"))
        .1;
    // Free (sibling) hash byte ranges = present hashes that are not ours.
    let sibling: Vec<(usize, usize)> = ranges
        .iter()
        .filter(|(c, _)| *c != child_idx)
        .map(|(_, r)| *r)
        .collect();
    let is_sibling_byte = |i: usize| sibling.iter().any(|&(s, e)| i >= s && i < e);
    let is_leaf_hash_byte = |i: usize| i >= our.0 && i < our.1;

    let mut c = Circuit::new();
    let mut msg_bits: Vec<Lin> = Vec::with_capacity(root_node.len() * 8);
    let mut input_positions = Vec::new();
    for (byte_i, &b) in root_node.iter().enumerate() {
        for j in 0..8 {
            if is_sibling_byte(byte_i) {
                // Free witness bit (private sibling hash).
                input_positions.push((byte_i, j));
                msg_bits.push(c.input());
            } else if is_leaf_hash_byte(byte_i) {
                // Public constant = leaf_hash (verifier-computed), NOT root_node's
                // own bytes — so the circuit is defined by (framing, leaf_hash).
                let bit = (leaf_hash[byte_i - our.0] >> j) & 1 == 1;
                msg_bits.push(if bit { Circuit::one() } else { Circuit::zero() });
            } else {
                // Public framing constant.
                let bit = (b >> j) & 1 == 1;
                msg_bits.push(if bit { Circuit::one() } else { Circuit::zero() });
            }
        }
    }
    let raw = keccak256_full(&mut c, &msg_bits, root_node.len());

    // Reorder digest bits byte-major (linear index = 8*byte + bit) and copy them
    // to a 128-aligned contiguous region so they form 2 packed witness words.
    let ordered: Vec<Lin> = (0..32)
        .flat_map(|byte| (0..8).map(move |bit| (byte, bit)))
        .map(|(byte, bit)| raw[(byte / 8) * 64 + 8 * (byte % 8) + bit].clone())
        .collect();
    // Pad width up to a 256-boundary so the two digest words start at an EVEN
    // packed-word index — they then differ in exactly bit 0, which the fold
    // sumcheck (flock_bind) reduces to a single opening point.
    while c.width() % 256 != 0 {
        c.and(&Circuit::one(), &Circuit::one()); // fresh wire = 1
    }
    let digest_word0 = c.width() / 128;
    // Force a fresh contiguous wire per digest bit (`commit` would no-op on the
    // already-single-column keccak outputs, leaving them scattered).
    let one = Circuit::one();
    let digest: Vec<Lin> = ordered.iter().map(|l| c.and(l, &one)).collect();

    StorageCircuit {
        circuit: c,
        digest,
        digest_word0,
        root_len: root_node.len(),
        input_positions,
    }
}

impl StorageCircuit {
    /// Fill the free sibling inputs from the real root node bytes, in allocation
    /// order, returning the input-bit vector for `Circuit::witness`.
    pub fn inputs_from(&self, root_node: &[u8]) -> Vec<bool> {
        self.input_positions
            .iter()
            .map(|&(byte, bit)| (root_node[byte] >> bit) & 1 == 1)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak256;
    use eth_trie::{EthTrie, MemoryDB, Trie};
    use std::sync::Arc;

    /// Build a real 2-node storage trie and return
    /// (root_node, leaf_node, storage_root, key).
    fn two_node_trie() -> (Vec<u8>, Vec<u8>, [u8; 32], [u8; 32]) {
        let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
        let mut seen = std::collections::HashSet::new();
        let mut chosen: Option<[u8; 32]> = None;
        let mut n = 0;
        let mut slot = [0u8; 32];
        for s in 0u8..40 {
            slot[31] = s;
            let key = keccak256(&slot);
            if !seen.insert(key[0] >> 4) {
                continue;
            }
            let word = [0x11u8 + s; 32];
            let mut leafval = vec![0x80 + 32u8];
            leafval.extend_from_slice(&word);
            trie.insert(&key, &leafval).unwrap();
            if chosen.is_none() {
                chosen = Some(key);
            }
            n += 1;
            if n >= 4 {
                break;
            }
        }
        let key = chosen.unwrap();
        let root = trie.root_hash().unwrap().0;
        let proof = trie.get_proof(&key).unwrap();
        (proof[0].clone(), proof[1].clone(), root, key)
    }

    #[test]
    fn storage_circuit_computes_storage_root() {
        let (root_node, leaf_node, storage_root, key) = two_node_trie();
        let leaf_hash = keccak256(&leaf_node);
        assert_eq!(root_node.len(), 147, "expected 147-byte branch");

        let sc = build_2node(&root_node, &key, &leaf_hash);
        let low = sc.circuit.build();

        // Evaluate with the real sibling witness; the in-circuit digest must
        // equal the public storage_root bit-for-bit.
        let inputs = sc.inputs_from(&root_node);
        let val = sc.circuit.eval(&inputs, low.k);
        for i in 0..32 {
            for j in 0..8 {
                // digest is byte-major: linear index 8*byte + bit.
                assert_eq!(
                    Circuit::read(&sc.digest[8 * i + j], &val),
                    (storage_root[i] >> j) & 1 == 1,
                    "digest byte {i} bit {j}"
                );
            }
        }
        // The two digest words align to packed words for direct binding.
        assert_eq!(low.k % 128, 0);
        assert!((sc.digest_word0 + 2) * 128 <= low.k, "digest words in block 0");
        // And the whole R1CS is satisfied by the replicated witness.
        assert!(
            low.r1cs.satisfies(&sc.circuit.witness(&inputs, &low)),
            "storage R1CS satisfied"
        );
    }
}
