//! In-circuit Ethereum **storage proof** statement for a path of `N` hashed MPT
//! nodes (`root -> … -> parent-of-leaf`).
//!
//! Public: `(storage_root, slot, value)` and each node's *occupancy template*
//! (which child slots are present — a privacy leak, NOT a soundness compromise)
//! plus the on-path child offsets. Private witness: the sibling child hashes.
//!
//! The verifier computes `leaf = rlp([compact(keccak(slot)[1..]), rlp(value)])`
//! and `leaf_hash = keccak256(leaf)` natively — these are public functions of the
//! public inputs. [`build_path`] then hashes each node in-circuit with its
//! framing bytes as CONSTANTS, its sibling hashes as free inputs, and its on-path
//! child slot wired directly to the child's own in-circuit digest (the deepest
//! node uses `leaf_hash` as its child constant). So the R1CS forces
//! `child_slot == keccak256(child_node)` down the whole chain by construction.
//! Binding only the ROOT digest to the public `storage_root` (see
//! [`crate::flock_storage`]) closes the proof: by collision resistance the whole
//! sibling witness is forced to the real values, so the real trie genuinely maps
//! `slot -> value` under `storage_root`.

use crate::circuit::{Circuit, Lin};
use crate::keccak256;
use crate::keccak_circuit::keccak256_full;
use crate::rlp::{self, Rlp};

/// A built storage-statement circuit for a path of `N` hashed nodes
/// (root -> ... -> parent-of-leaf).
pub struct StorageCircuit {
    pub circuit: Circuit,
    /// The 256 root-digest wires, byte-major, copied to a 256-aligned region so
    /// they occupy exactly 2 packed witness words for the folded binding.
    pub digest: Vec<Lin>,
    /// Packed-word index of the first digest word (the second is `+1`).
    pub digest_word0: usize,
    /// Number of hashed nodes.
    pub n_nodes: usize,
    /// `(node_index, byte, bit)` positions of the free sibling-hash input wires,
    /// in allocation order — used to fill the witness from the real nodes.
    pub input_positions: Vec<(usize, usize, usize)>,
    /// Per-node byte-major digest wires (`node_digests[i][8*byte+bit]`), for
    /// debugging the chain-of-hashes wiring.
    pub node_digests: Vec<Vec<Lin>>,
}

/// Byte ranges `(start, end)` of every 32-byte string item in a node's top-level
/// RLP list — i.e. all child-hash slots (branch children or an extension child),
/// regardless of node type. Offsets are relative to `node`.
fn hash_regions(node: &[u8]) -> Vec<(usize, usize)> {
    let base = node.as_ptr() as usize;
    let items = match rlp::decode(node).expect("node is valid RLP") {
        Rlp::List(items) => items,
        Rlp::Bytes(_) => panic!("node is not a list"),
    };
    items
        .iter()
        .filter_map(|it| match it {
            Rlp::Bytes(b) if b.len() == 32 => {
                let start = b.as_ptr() as usize - base;
                Some((start, start + 32))
            }
            _ => None,
        })
        .collect()
}

fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}

/// True if `hash` is hash-referenced inside `node` (not inlined) — used to pick
/// cleanly-linked proof paths.
pub fn hash_regions_contains(node: &[u8], hash: &[u8; 32]) -> bool {
    find_subslice(node, hash).is_some()
}

/// Reorder keccak output wires (lane index `(b/8)*64 + 8*(b%8) + bit`) into
/// byte-major order (index `8*byte + bit`).
fn byte_major(raw: &[Lin]) -> Vec<Lin> {
    (0..32)
        .flat_map(|b| (0..8).map(move |j| (b, j)))
        .map(|(b, j)| raw[(b / 8) * 64 + 8 * (b % 8) + j].clone())
        .collect()
}

/// Build the storage circuit for a path of hashed nodes `[root, …, parent-of-leaf]`.
///
/// Links are by construction: each node's child-slot (where the next node's hash
/// sits) is wired directly to that child's in-circuit digest — so the R1CS itself
/// forces `child_slot == keccak256(child_node)` down the whole chain. The deepest
/// node's child-slot is pinned to the public `leaf_hash`; sibling hashes are free
/// witness; framing bytes are public constants. Only the root digest is exposed
/// for the public `storage_root` binding.
/// The on-path child-slot byte offset for each hashed node — public structural
/// data (computed from the real nodes). Must be passed to `build_path` so the
/// verifier (whose sibling bytes are zeroed) uses the same offsets rather than
/// recomputing child hashes from altered node bytes.
pub fn child_offsets(hash_nodes: &[&[u8]], leaf_hash: &[u8; 32]) -> Vec<usize> {
    let n = hash_nodes.len();
    (0..n)
        .map(|i| {
            let ch = if i + 1 == n {
                *leaf_hash
            } else {
                keccak256(hash_nodes[i + 1])
            };
            find_subslice(hash_nodes[i], &ch)
                .unwrap_or_else(|| panic!("child hash not found in node {i}"))
        })
        .collect()
}

pub fn build_path(
    hash_nodes: &[&[u8]],
    leaf_hash: &[u8; 32],
    child_offs: &[usize],
) -> StorageCircuit {
    let n = hash_nodes.len();
    assert!(n >= 1);
    assert_eq!(child_offs.len(), n);
    let mut c = Circuit::new();
    let mut digests: Vec<Vec<Lin>> = vec![Vec::new(); n]; // byte-major, filled deepest-first
    let mut input_positions: Vec<(usize, usize, usize)> = Vec::new();

    for i in (0..n).rev() {
        let node = hash_nodes[i];
        let child_off = child_offs[i];
        let regions = hash_regions(node);
        let is_child = |b: usize| b >= child_off && b < child_off + 32;
        let is_sibling = |b: usize| {
            regions
                .iter()
                .any(|&(s, e)| b >= s && b < e && s != child_off)
        };

        let mut msg: Vec<Lin> = Vec::with_capacity(node.len() * 8);
        for (byte_i, &bb) in node.iter().enumerate() {
            for j in 0..8 {
                if is_child(byte_i) {
                    let b = byte_i - child_off;
                    if i + 1 == n {
                        let bit = (leaf_hash[b] >> j) & 1 == 1;
                        msg.push(if bit { Circuit::one() } else { Circuit::zero() });
                    } else {
                        // Wire the child's digest output directly into this slot.
                        msg.push(digests[i + 1][8 * b + j].clone());
                    }
                } else if is_sibling(byte_i) {
                    input_positions.push((i, byte_i, j));
                    msg.push(c.input());
                } else {
                    let bit = (bb >> j) & 1 == 1;
                    msg.push(if bit { Circuit::one() } else { Circuit::zero() });
                }
            }
        }
        let raw = keccak256_full(&mut c, &msg, node.len());
        digests[i] = byte_major(&raw);
    }

    // Root digest -> 256-aligned 2-word region for the folded binding.
    while c.width() % 256 != 0 {
        c.and(&Circuit::one(), &Circuit::one());
    }
    let digest_word0 = c.width() / 128;
    let one = Circuit::one();
    let digest: Vec<Lin> = digests[0].iter().map(|l| c.and(l, &one)).collect();

    StorageCircuit {
        circuit: c,
        digest,
        digest_word0,
        n_nodes: n,
        input_positions,
        node_digests: digests,
    }
}

/// 2-node convenience wrapper (root branch -> leaf).
pub fn build_2node(root_node: &[u8], _key: &[u8; 32], leaf_hash: &[u8; 32]) -> StorageCircuit {
    let hn = [root_node];
    let offs = child_offsets(&hn, leaf_hash);
    build_path(&hn, leaf_hash, &offs)
}

impl StorageCircuit {
    /// Fill the free sibling inputs from the real hashed nodes, in allocation order.
    pub fn inputs_from_path(&self, hash_nodes: &[&[u8]]) -> Vec<bool> {
        self.input_positions
            .iter()
            .map(|&(ni, byte, bit)| (hash_nodes[ni][byte] >> bit) & 1 == 1)
            .collect()
    }
    /// 2-node convenience: single root node.
    pub fn inputs_from(&self, root_node: &[u8]) -> Vec<bool> {
        self.inputs_from_path(&[root_node])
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
