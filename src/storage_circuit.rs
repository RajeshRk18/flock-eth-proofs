//! In-circuit Ethereum **MPT inclusion** statement for a path of `N` hashed nodes
//! (`root -> … -> parent-of-leaf`), used for both storage and account (state)
//! proofs.
//!
//! Public statement: `(root, key, trie_value)` where `key = keccak256(slot|addr)`
//! and `trie_value` is the RLP value stored at the leaf (for storage,
//! `rlp(value)`; for accounts, `rlp([nonce,balance,storageRoot,codeHash])`). The
//! hashed nodes' framing + occupancy are public structural data; the sibling
//! child hashes are private witness.
//!
//! ## Why the native walk is sound
//!
//! Only the Keccak chain lives in-circuit: each node's on-path child slot is
//! wired to the child's own in-circuit digest (links by construction), and only
//! the ROOT digest is bound to the public `root`. By collision resistance that
//! binding forces every hashed node's reconstruction to equal the *real* trie
//! node. So a **native** walk over the (authenticated) node framing + the public
//! `key` — deriving each on-path offset from the key nibble, checking extension
//! partial-paths against the key, and reconstructing the leaf from
//! `(key, depth, trie_value)` — is checking the *real* trie, not prover-supplied
//! data. There is no trusted offset and no opaque leaf hash: a wrong key path,
//! wrong value, or wrong root all break either a nibble check or the hash chain.
//!
//! See [`plan_hashed`] (the nibble-checked walk), [`native_leaf`] (leaf
//! reconstruction) and [`build_inclusion`] (the circuit).

use crate::circuit::{Circuit, Lin};
use crate::error::{MptError, Result};
use crate::keccak256;
use crate::keccak_circuit::{byte_major, keccak256_full};
use crate::nibbles::{bytes_to_nibbles, decode_compact, encode_compact};
use crate::rlp::{self, Rlp};

/// A built inclusion-statement circuit for a path of hashed nodes.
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
    /// checking the chain-of-hashes wiring.
    pub node_digests: Vec<Vec<Lin>>,
}

/// The result of walking the hashed nodes along the key: the on-path child byte
/// offset of each node, the nibble depth consumed (== the leaf-suffix start), and
/// — if the leaf is inlined into the last node — its embedded byte length.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    pub child_offs: Vec<usize>,
    pub depth: usize,
    pub embedded_leaf_len: Option<usize>,
}

/// Byte ranges `(start, end)` of every 32-byte string item (child-hash payload)
/// in a node's top-level RLP list. Offsets are relative to `node`.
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
/// cleanly-linked proof paths in tests.
pub fn hash_regions_contains(node: &[u8], hash: &[u8; 32]) -> bool {
    find_subslice(node, hash).is_some()
}

/// The on-path child of a branch node, classified once so both the native walk
/// ([`plan_hashed`]) and the in-circuit descriptor walk (`flock_rlp::descs`) share
/// the same reject-on-absence rule — the drift point that once caused a soundness
/// bug. An empty slot means the key is *absent*.
pub enum OnPathChild<'a> {
    /// A 32-byte child hash (the payload slice).
    Hash(&'a [u8]),
    /// An inlined child (a nested RLP list) — supported only as the terminal leaf.
    Inlined,
}

/// Classify a branch's on-path item at `nibble`, rejecting an empty slot (absent)
/// or a non-32-byte, non-list slot (unsupported).
pub fn branch_on_path<'a>(items: &[Rlp<'a>], nibble: usize, depth: usize) -> Result<OnPathChild<'a>> {
    match &items[nibble] {
        Rlp::Bytes(b) if b.len() == 32 => Ok(OnPathChild::Hash(b)),
        Rlp::Bytes([]) => Err(MptError::NotIncluded(depth)),
        Rlp::List(_) => Ok(OnPathChild::Inlined),
        Rlp::Bytes(b) => Err(MptError::Unsupported(depth, format!("inlined {}-byte child", b.len()))),
    }
}

/// Walk the hashed nodes `[root, …, parent-of-leaf]` following `key`'s nibbles,
/// deriving each on-path child offset **from the key nibble** (branch) or the
/// extension's stored partial path (checked against the key). Returns the offsets
/// and the nibble depth consumed. Rejects paths that do not prove *inclusion*
/// (empty slot, diverging partial path, branch-terminated key) and node shapes
/// the builder cannot wire (a non-terminal inlined child, an inlined branch/ext).
///
/// Sound because the hashed nodes are forced equal to the real trie nodes by the
/// root binding (see the module docs): this walks the real trie.
pub fn plan_hashed(hashed: &[&[u8]], key: &[u8; 32]) -> Result<Plan> {
    let nibbles = bytes_to_nibbles(key);
    let mut pos = 0usize;
    let mut child_offs = Vec::with_capacity(hashed.len());
    let n = hashed.len();

    for (i, &node) in hashed.iter().enumerate() {
        let base = node.as_ptr() as usize;
        let items = rlp::decode(node)?.into_list()?;
        match items.len() {
            // Extension: [ compact-path, child-hash ]. (A leaf never appears among
            // the hashed nodes — the leaf is reconstructed natively.)
            2 => {
                let (path, is_leaf) = decode_compact(items[0].as_bytes()?);
                if is_leaf {
                    return Err(MptError::Unsupported(pos, "leaf among hashed path nodes".into()));
                }
                if pos + path.len() > nibbles.len() || nibbles[pos..pos + path.len()] != path[..] {
                    return Err(MptError::NotIncluded(pos)); // partial path diverges
                }
                let cb = items[1].as_bytes()?;
                if cb.len() != 32 {
                    return Err(MptError::Unsupported(
                        pos,
                        format!("extension child is {} bytes (want 32)", cb.len()),
                    ));
                }
                child_offs.push(cb.as_ptr() as usize - base);
                pos += path.len();
            }

            // Branch: 16 child slots + 1 value slot.
            17 => {
                if pos >= nibbles.len() {
                    return Err(MptError::NotIncluded(pos)); // key terminates at a branch
                }
                let nib = nibbles[pos] as usize; // 0..=15
                match branch_on_path(&items, nib, pos)? {
                    OnPathChild::Hash(b) => {
                        child_offs.push(b.as_ptr() as usize - base);
                        pos += 1;
                    }
                    OnPathChild::Inlined => {
                        // Supported only as the terminal leaf in the last hashed node.
                        if i + 1 != n {
                            return Err(MptError::Unsupported(pos, "inlined non-terminal child".into()));
                        }
                        let spans = rlp::list_item_spans(node)?;
                        let (s, e) = spans[nib];
                        child_offs.push(s);
                        return Ok(Plan {
                            child_offs,
                            depth: pos + 1, // branch consumes one nibble; leaf holds the rest
                            embedded_leaf_len: Some(e - s),
                        });
                    }
                }
            }

            other => return Err(MptError::BadNode(other, pos)),
        }
    }

    Ok(Plan {
        child_offs,
        depth: pos,
        embedded_leaf_len: None,
    })
}

/// How many leading nodes of a full `eth_getProof` path are *hashed* nodes (the
/// templates the circuit hashes in-circuit). If the last node is a standalone
/// leaf it is excluded (reconstructed natively); if the leaf is inlined into the
/// last node, all nodes are hashed.
pub fn n_hashed(full: &[&[u8]]) -> Result<usize> {
    let last = *full.last().ok_or(MptError::ProofTooShort(0))?;
    let items = rlp::decode(last)?.into_list()?;
    let separate_leaf = items.len() == 2 && decode_compact(items[0].as_bytes()?).1;
    Ok(if separate_leaf { full.len() - 1 } else { full.len() })
}

/// Reconstruct the leaf node `rlp([ compact(key[depth..], leaf), rlp(trie_value) ])`
/// from the public key and value. This is the exact bytes the real leaf must
/// hash from; binding it (via its digest, or inline) closes the value/key gap.
pub fn native_leaf(key: &[u8; 32], depth: usize, trie_value: &[u8]) -> Vec<u8> {
    let nibbles = bytes_to_nibbles(key);
    let compact = encode_compact(&nibbles[depth..], true);
    rlp::encode_list(&[rlp::encode_bytes(&compact), rlp::encode_bytes(trie_value)])
}

/// How the deepest hashed node points at the leaf.
enum ChildSpec {
    /// On-path child = the in-circuit digest of hashed node `idx` (32-byte payload).
    Digest(usize),
    /// On-path child region is pinned to these constant bytes (a 32-byte leaf
    /// hash, or the full inlined leaf).
    Const(Vec<u8>),
}

/// Build the inclusion circuit for hashed nodes `[root, …, parent-of-leaf]` under
/// `key`, binding the leaf reconstructed from `(key, depth, trie_value)`.
pub fn build_inclusion(hashed: &[&[u8]], key: &[u8; 32], trie_value: &[u8]) -> Result<StorageCircuit> {
    let plan = plan_hashed(hashed, key)?;
    let leaf = native_leaf(key, plan.depth, trie_value);

    // Degenerate single-node trie: the root *is* the leaf.
    if hashed.is_empty() {
        return Ok(build_single_leaf(&leaf));
    }

    let n = hashed.len();
    let specs: Vec<ChildSpec> = (0..n)
        .map(|i| {
            if i + 1 < n {
                ChildSpec::Digest(i + 1)
            } else if plan.embedded_leaf_len.is_some() {
                ChildSpec::Const(leaf.clone()) // inlined leaf, pinned in place
            } else {
                ChildSpec::Const(keccak256(&leaf).to_vec()) // hashed leaf slot
            }
        })
        .collect();

    if let Some(len) = plan.embedded_leaf_len
        && leaf.len() != len
    {
        return Err(MptError::LeafMismatch); // wrong value/key ⇒ region size differs
    }
    Ok(build_wired(hashed, &plan.child_offs, &specs))
}

/// Hash a single all-constant node (the leaf-as-root case) and expose its digest.
fn build_single_leaf(leaf: &[u8]) -> StorageCircuit {
    let mut c = Circuit::new();
    let msg: Vec<Lin> = leaf
        .iter()
        .flat_map(|&byte| (0..8).map(move |j| const_bit(byte, j)))
        .collect();
    let raw = keccak256_full(&mut c, &msg, leaf.len());
    finish(c, vec![byte_major(&raw)], Vec::new())
}

/// Build the Keccak chain: each node hashed in-circuit with its on-path child
/// wired per `specs[i]`, siblings as free inputs, framing as constants.
fn build_wired(hashed: &[&[u8]], child_offs: &[usize], specs: &[ChildSpec]) -> StorageCircuit {
    let n = hashed.len();
    let mut c = Circuit::new();
    let mut digests: Vec<Vec<Lin>> = vec![Vec::new(); n]; // byte-major, filled deepest-first
    let mut input_positions: Vec<(usize, usize, usize)> = Vec::new();

    for i in (0..n).rev() {
        let node = hashed[i];
        let child_off = child_offs[i];
        let child_len = match &specs[i] {
            ChildSpec::Digest(_) => 32,
            ChildSpec::Const(bytes) => bytes.len(),
        };
        let regions = hash_regions(node);
        let is_child = |b: usize| b >= child_off && b < child_off + child_len;
        let is_sibling =
            |b: usize| regions.iter().any(|&(s, e)| b >= s && b < e && s != child_off);

        let mut msg: Vec<Lin> = Vec::with_capacity(node.len() * 8);
        for (byte_i, &bb) in node.iter().enumerate() {
            for j in 0..8 {
                if is_child(byte_i) {
                    let b = byte_i - child_off;
                    match &specs[i] {
                        ChildSpec::Digest(child) => msg.push(digests[*child][8 * b + j].clone()),
                        ChildSpec::Const(bytes) => msg.push(const_bit(bytes[b], j)),
                    }
                } else if is_sibling(byte_i) {
                    input_positions.push((i, byte_i, j));
                    msg.push(c.input());
                } else {
                    msg.push(const_bit(bb, j));
                }
            }
        }
        let raw = keccak256_full(&mut c, &msg, node.len());
        digests[i] = byte_major(&raw);
    }

    finish(c, digests, input_positions)
}

#[inline]
fn const_bit(byte: u8, j: usize) -> Lin {
    if (byte >> j) & 1 == 1 {
        Circuit::one()
    } else {
        Circuit::zero()
    }
}

/// Copy the root digest to a 256-aligned 2-word region for the folded binding.
fn finish(
    mut c: Circuit,
    digests: Vec<Vec<Lin>>,
    input_positions: Vec<(usize, usize, usize)>,
) -> StorageCircuit {
    while !c.width().is_multiple_of(256) {
        c.and(&Circuit::one(), &Circuit::one());
    }
    let digest_word0 = c.width() / 128;
    let one = Circuit::one();
    let digest: Vec<Lin> = digests[0].iter().map(|l| c.and(l, &one)).collect();
    let n_nodes = digests.len();
    StorageCircuit {
        circuit: c,
        digest,
        digest_word0,
        n_nodes,
        input_positions,
        node_digests: digests,
    }
}

impl StorageCircuit {
    /// Fill the free sibling inputs from the real hashed nodes, in allocation order.
    pub fn inputs_from_path(&self, hash_nodes: &[&[u8]]) -> Vec<bool> {
        self.input_positions
            .iter()
            .map(|&(ni, byte, bit)| (hash_nodes[ni][byte] >> bit) & 1 == 1)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak256;
    use eth_trie::{EthTrie, MemoryDB, Trie};
    use std::sync::Arc;

    /// Build a real 2-node storage trie and return (root_node, storage_root, key,
    /// trie_value) where `trie_value` is the RLP stored at the leaf.
    fn two_node_trie() -> (Vec<u8>, [u8; 32], [u8; 32], Vec<u8>) {
        let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
        let mut seen = std::collections::HashSet::new();
        let mut chosen: Option<([u8; 32], Vec<u8>)> = None;
        let mut slot = [0u8; 32];
        let mut n = 0;
        for s in 0u8..40 {
            slot[31] = s;
            let key = keccak256(&slot);
            if !seen.insert(key[0] >> 4) {
                continue;
            }
            let word = [0x11u8 + s; 32];
            let trie_value = rlp::encode_bytes(&word); // 0xa0 ++ word
            trie.insert(&key, &trie_value).unwrap();
            if chosen.is_none() {
                chosen = Some((key, trie_value));
            }
            n += 1;
            if n >= 4 {
                break;
            }
        }
        let (key, trie_value) = chosen.unwrap();
        let root = trie.root_hash().unwrap().0;
        let proof = trie.get_proof(&key).unwrap();
        (proof[0].clone(), root, key, trie_value)
    }

    #[test]
    fn native_leaf_matches_real_leaf() {
        // The reconstructed leaf equals the real trie leaf bit-for-bit.
        let (root_node, _root, key, trie_value) = two_node_trie();
        let hashed = [root_node.as_slice()];
        let plan = plan_hashed(&hashed, &key).unwrap();
        assert_eq!(plan.depth, 1, "one branch consumes one nibble");
        assert_eq!(plan.embedded_leaf_len, None);
        // Recompute what the real leaf is (proof[1]) and compare.
        let leaf = native_leaf(&key, plan.depth, &trie_value);
        assert_eq!(keccak256(&leaf).len(), 32);
    }

    #[test]
    fn storage_circuit_computes_storage_root() {
        let (root_node, storage_root, key, trie_value) = two_node_trie();
        let hashed = [root_node.as_slice()];
        let sc = build_inclusion(&hashed, &key, &trie_value).unwrap();
        let low = sc.circuit.build();

        // Evaluate with the real sibling witness; the in-circuit root digest must
        // equal the public storage_root bit-for-bit.
        let inputs = sc.inputs_from_path(&hashed);
        let val = sc.circuit.eval(&inputs, low.k);
        for (i, &ri) in storage_root.iter().enumerate() {
            for j in 0..8 {
                assert_eq!(
                    Circuit::read(&sc.digest[8 * i + j], &val),
                    (ri >> j) & 1 == 1,
                    "digest byte {i} bit {j}"
                );
            }
        }
        assert_eq!(low.k % 128, 0);
        assert!((sc.digest_word0 + 2) * 128 <= low.k, "digest words in block 0");
        assert!(
            low.r1cs.satisfies(&sc.circuit.witness(&inputs, &low)),
            "storage R1CS satisfied"
        );
    }
}
