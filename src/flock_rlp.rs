//! End-to-end **in-circuit-RLP** storage inclusion proof through Flock, with the
//! node bytes as **private witness**.
//!
//! Unlike [`crate::flock_storage`] (which derives the on-path offsets natively
//! from public templates), here the whole routing is proven *in-circuit*: each
//! node's bytes are free witness, an in-circuit RLP scan ([`crate::rlp_circuit`])
//! locates item `#nibble`, and the child digest is wired there by a mask — so the
//! verifier never receives the node bytes, only their lengths (the public
//! structure). The sibling hashes / node contents stay hidden.
//!
//! v1 covers all-branch paths (the common storage shape); extension/leaf-in-node
//! and generic RLP length forms extend the scanner.

use flock_prover::challenger::{Challenger, FsChallenger};
use flock_prover::field::F128;
use flock_prover::lincheck::{QuirkyPoint, pack_z_lincheck_from_packed};
use flock_prover::pcs::ligerito::LigeritoProfile;
use flock_prover::pcs::{
    self, BatchOpeningProofLigerito, Commitment, PackedDirectClaimRef, PcsParams,
};
use flock_prover::prover::prove_fast_core;
use flock_prover::verifier::{self, VerifyError};
use flock_prover::zerocheck::PaddingSpec;

use crate::account;
use crate::circuit::{Circuit, Lin};
use crate::error::{MptError, Result};
use crate::flock_bind::{FoldProof, fold_claim, fold_claim_point, fold_prove, fold_verify, root_weights};
use crate::keccak256;
use crate::keccak_circuit::{byte_major, keccak256_full, keccak256_var};
use crate::nibbles::bytes_to_nibbles;
use crate::rlp;
use crate::rlp_circuit::{
    branch_payload_start, const_bytes, parse_node_len, scan_branch, wire_child_message,
    wire_inlined_leaf_message,
};

/// Fixed buffer every scanned (branch) node is hashed in, so its byte length is
/// never revealed — the R1CS shape is the same for a 67-byte and a 532-byte
/// branch. 4 Keccak blocks (544 bytes) covers storage branches (≤ 532 bytes).
pub const MAXNODE: usize = 544;
const MAXBLOCKS: usize = MAXNODE / 136;
use crate::storage_circuit::native_leaf;

/// Public structural descriptor of a hashed node (carries no byte values). The
/// verifier rebuilds the exact circuit from these + the public key.
#[derive(Clone, Debug)]
pub enum NodeDesc {
    /// A 17-item branch: bytes are private witness, hashed in a fixed [`MAXNODE`]
    /// buffer so the byte length is hidden; only `payload_start` (a 1-bit header
    /// class) is public. Routing is scanned in-circuit.
    Branch { payload_start: usize },
    /// A branch whose on-path item is an **inlined leaf** (the deepest node): the
    /// leaf (public) is pinned in-place; siblings stay private witness.
    BranchLeaf { payload_start: usize },
    /// A 2-item extension consuming `plen` key nibbles: fully public (its compact
    /// path is a function of the key), so built from constants + a wired child.
    Ext { plen: usize },
}

/// How the deepest node terminates the path.
enum Leaf {
    /// Deepest node's on-path child is `keccak(native_leaf)` (a 32-byte hash).
    Hashed([u8; 32]),
    /// Deepest node (a `BranchLeaf`) embeds `native_leaf` inline.
    Inlined(Vec<u8>),
}

/// RLP list header for a payload of `payload_len` bytes.
fn list_header(payload_len: usize) -> Vec<u8> {
    if payload_len <= 55 {
        return vec![0xc0 + payload_len as u8];
    }
    let be = payload_len.to_be_bytes();
    let first = be.iter().position(|&x| x != 0).unwrap();
    let be = &be[first..];
    let mut h = vec![0xf7 + be.len() as u8];
    h.extend_from_slice(be);
    h
}

/// The constant prefix bytes `header ++ rlp(compact) ++ 0xa0` of an extension
/// node consuming `plen` nibbles at `depth`, plus the child-hash byte offset.
fn ext_prefix(key: &[u8; 32], depth: usize, plen: usize) -> (Vec<u8>, usize, usize) {
    let nibbles = bytes_to_nibbles(key);
    let compact = crate::nibbles::encode_compact(&nibbles[depth..depth + plen], false);
    let compact_item = rlp::encode_bytes(&compact);
    let payload_len = compact_item.len() + 33; // + (0xa0 ++ 32-byte child)
    let mut prefix = list_header(payload_len);
    prefix.extend_from_slice(&compact_item);
    prefix.push(0xa0);
    let child_off = prefix.len();
    (prefix.clone(), child_off, child_off + 32)
}

/// Per-node build recipe resolved from a [`NodeDesc`] + key.
enum NodeBuild {
    Branch { payload_start: usize, nibble: usize },
    BranchLeaf { payload_start: usize, nibble: usize },
    Ext { prefix: Vec<u8>, child_off: usize, len: usize },
}

/// Resolve descriptors into build recipes and the total nibble depth consumed.
fn build_plans(descs: &[NodeDesc], key: &[u8; 32]) -> (Vec<NodeBuild>, usize) {
    let nibbles = bytes_to_nibbles(key);
    let mut depth = 0usize;
    let mut plans = Vec::with_capacity(descs.len());
    for d in descs {
        match *d {
            NodeDesc::Branch { payload_start } => {
                plans.push(NodeBuild::Branch { payload_start, nibble: nibbles[depth] as usize });
                depth += 1;
            }
            NodeDesc::BranchLeaf { payload_start } => {
                plans.push(NodeBuild::BranchLeaf { payload_start, nibble: nibbles[depth] as usize });
                depth += 1;
            }
            NodeDesc::Ext { plen } => {
                let (prefix, child_off, len) = ext_prefix(key, depth, plen);
                plans.push(NodeBuild::Ext { prefix, child_off, len });
                depth += plen;
            }
        }
    }
    (plans, depth)
}

fn regroup(digest256: &[Lin]) -> Vec<Vec<Lin>> {
    (0..32).map(|b| (0..8).map(|j| digest256[8 * b + j].clone()).collect()).collect()
}

/// A built inclusion circuit (branch node bytes are the witness inputs).
pub struct BranchChain {
    pub circuit: Circuit,
    /// Root digest wires, byte-major, in a 256-aligned 2-word region.
    pub digest: Vec<Lin>,
    pub digest_word0: usize,
    descs: Vec<NodeDesc>,
}

/// Build the in-circuit-RLP chain for `[root, …, parent-of-leaf]` (branches and
/// extensions). Each node's on-path child is wired to the next node's in-circuit
/// digest; the deepest node's child is the public `leaf_hash`.
fn build_chain(descs: &[NodeDesc], key: &[u8; 32], leaf: &Leaf) -> BranchChain {
    let (plans, _depth) = build_plans(descs, key);
    let n = plans.len();
    let mut c = Circuit::new();
    let mut digests: Vec<Vec<Lin>> = vec![Vec::new(); n]; // byte-major, deepest first

    for i in (0..n).rev() {
        let child: Vec<Vec<Lin>> = if i + 1 == n {
            match leaf {
                Leaf::Hashed(h) => const_bytes(h),
                Leaf::Inlined(_) => Vec::new(), // deepest node pins the leaf itself
            }
        } else {
            regroup(&digests[i + 1])
        };
        let raw = match &plans[i] {
            NodeBuild::Branch { payload_start, nibble } => {
                // Fixed MAXNODE buffer + in-circuit length ⇒ size hidden.
                let nb: Vec<Lin> = (0..MAXNODE * 8).map(|_| c.input()).collect();
                let len_bits = parse_node_len(&mut c, &nb, *payload_start);
                let scan = scan_branch(&mut c, &nb, *payload_start, MAXNODE - payload_start);
                let msg = wire_child_message(
                    &mut c, &nb, &scan, *payload_start, MAXNODE, *nibble, &child, &len_bits,
                );
                keccak256_var(&mut c, &msg, &len_bits, MAXBLOCKS)
            }
            NodeBuild::BranchLeaf { payload_start, nibble } => {
                let leaf_bytes = match leaf {
                    Leaf::Inlined(b) => b.as_slice(),
                    Leaf::Hashed(_) => unreachable!("BranchLeaf requires an inlined leaf"),
                };
                let nb: Vec<Lin> = (0..MAXNODE * 8).map(|_| c.input()).collect();
                let len_bits = parse_node_len(&mut c, &nb, *payload_start);
                let scan = scan_branch(&mut c, &nb, *payload_start, MAXNODE - payload_start);
                let msg = wire_inlined_leaf_message(
                    &mut c, &nb, &scan, *payload_start, MAXNODE, *nibble, leaf_bytes, &len_bits,
                );
                keccak256_var(&mut c, &msg, &len_bits, MAXBLOCKS)
            }
            NodeBuild::Ext { prefix, child_off, len } => {
                let mut msg: Vec<Lin> = Vec::with_capacity(len * 8);
                for q in 0..*len {
                    if q < *child_off {
                        let byte = prefix[q];
                        msg.extend((0..8).map(|j| {
                            if (byte >> j) & 1 == 1 { Circuit::one() } else { Circuit::zero() }
                        }));
                    } else {
                        let b = q - child_off;
                        msg.extend((0..8).map(|j| child[b][j].clone()));
                    }
                }
                keccak256_full(&mut c, &msg, *len)
            }
        };
        digests[i] = byte_major(&raw);
    }

    while c.width() % 256 != 0 {
        c.and(&Circuit::one(), &Circuit::one());
    }
    let digest_word0 = c.width() / 128;
    let one = Circuit::one();
    let digest: Vec<Lin> = digests[0].iter().map(|l| c.and(l, &one)).collect();

    BranchChain { circuit: c, digest, digest_word0, descs: descs.to_vec() }
}

impl BranchChain {
    /// The witness: branch node bytes only (extensions have no inputs),
    /// deepest-first, matching input allocation order.
    pub fn witness_bits(&self, nodes: &[&[u8]]) -> Vec<bool> {
        let n = self.descs.len();
        let mut v = Vec::new();
        for i in (0..n).rev() {
            if matches!(self.descs[i], NodeDesc::Branch { .. } | NodeDesc::BranchLeaf { .. }) {
                // Real node bytes, zero-padded to the fixed MAXNODE buffer.
                for q in 0..MAXNODE {
                    let byte = nodes[i].get(q).copied().unwrap_or(0);
                    for j in 0..8 {
                        v.push((byte >> j) & 1 == 1);
                    }
                }
            }
        }
        v
    }
}

// --- flock proving plumbing (mirrors flock_storage) ---

use crate::flock_bind::{BoundProof, ProofError, prove_bound, verify_bound};

/// Domain separator for the in-circuit-RLP prover's transcript.
const DOMAIN: &[u8] = b"flock-eth-proofs/rlp-inclusion";

/// Stable error name for callers.
pub use crate::flock_bind::ProofError as RlpError;

/// An in-circuit-RLP storage proof: the proving frame + the public per-node
/// structure the verifier rebuilds from — **not** the bytes.
pub struct RlpProof {
    pub bound: BoundProof,
    pub descs: Vec<NodeDesc>,
}

/// Public structural descriptors of a path (branches + extensions), and the total
/// nibble depth consumed. Derived by the prover from the real nodes.
fn descs(hashed: &[&[u8]], key: &[u8; 32]) -> Result<(Vec<NodeDesc>, usize)> {
    let nibbles = bytes_to_nibbles(key);
    let mut out = Vec::with_capacity(hashed.len());
    let mut depth = 0usize;
    for (i, &node) in hashed.iter().enumerate() {
        let items = rlp::decode(node)?.into_list()?;
        let last = i + 1 == hashed.len();
        match items.len() {
            17 => {
                let inlined_leaf = matches!(
                    crate::storage_circuit::branch_on_path(&items, nibbles[depth] as usize, depth)?,
                    crate::storage_circuit::OnPathChild::Inlined
                );
                if inlined_leaf && !last {
                    return Err(MptError::Unsupported(depth, "inlined non-terminal child".into()));
                }
                if node.len() > MAXNODE {
                    return Err(MptError::Unsupported(depth, "branch exceeds MAXNODE buffer".into()));
                }
                let ps = branch_payload_start(node);
                out.push(if inlined_leaf {
                    NodeDesc::BranchLeaf { payload_start: ps }
                } else {
                    NodeDesc::Branch { payload_start: ps }
                });
                depth += 1;
            }
            2 => {
                let (path, is_leaf) = crate::nibbles::decode_compact(items[0].as_bytes()?);
                if is_leaf {
                    return Err(MptError::Unsupported(depth, "leaf among hashed nodes".into()));
                }
                if depth + path.len() > nibbles.len() || nibbles[depth..depth + path.len()] != path[..] {
                    return Err(MptError::NotIncluded(depth));
                }
                out.push(NodeDesc::Ext { plen: path.len() });
                depth += path.len();
            }
            other => return Err(MptError::BadNode(other, i)),
        }
    }
    Ok((out, depth))
}

/// The deepest node's leaf binding: an inlined leaf (pinned) if the last node is a
/// `BranchLeaf`, else the leaf's hash (wired at the deepest on-path slot).
fn leaf_binding(node_descs: &[NodeDesc], key: &[u8; 32], depth: usize, trie_value: &[u8]) -> Leaf {
    let native = native_leaf(key, depth, trie_value);
    if matches!(node_descs.last(), Some(NodeDesc::BranchLeaf { .. })) {
        Leaf::Inlined(native)
    } else {
        Leaf::Hashed(keccak256(&native))
    }
}

/// Prove `trie[root]` maps `key` to `trie_value` (the RLP value at the leaf) with
/// the node bytes private. `hashed` are the path nodes `[root, …, parent-of-leaf]`
/// (the leaf may be a separate hashed node — excluded — or inlined in the last).
pub fn prove_inclusion_rlp(
    root: &[u8; 32],
    key: &[u8; 32],
    trie_value: &[u8],
    hashed: &[&[u8]],
) -> Result<RlpProof> {
    let (node_descs, depth) = descs(hashed, key)?;
    let leaf = leaf_binding(&node_descs, key, depth, trie_value);

    let chain = build_chain(&node_descs, key, &leaf);
    let low = chain.circuit.build_min_m(22);
    let z = {
        // witness = branch node bytes replicated across blocks (via Circuit::witness).
        let inputs = chain.witness_bits(hashed);
        chain.circuit.witness(&inputs, &low)
    };
    debug_assert!(low.r1cs.satisfies(&z));
    let bound = prove_bound(&low, chain.digest_word0, &z, DOMAIN, root, key, trie_value);
    Ok(RlpProof { bound, descs: node_descs })
}

/// Verify an in-circuit-RLP inclusion proof. The verifier rebuilds the circuit
/// from the public per-node descriptors + key + trie_value — never the node bytes.
pub fn verify_inclusion_rlp(
    proof: &RlpProof,
    root: &[u8; 32],
    key: &[u8; 32],
    trie_value: &[u8],
) -> std::result::Result<(), RlpError> {
    let (_plans, depth) = build_plans(&proof.descs, key);
    let leaf = leaf_binding(&proof.descs, key, depth, trie_value);

    let chain = build_chain(&proof.descs, key, &leaf);
    let low = chain.circuit.build_min_m(22);
    if low.m != proof.bound.m || chain.digest_word0 != proof.bound.digest_word0 {
        return Err(ProofError::Shape("circuit shape mismatch".into()));
    }
    verify_bound(&low, &proof.bound, DOMAIN, root, key, trie_value)
}

/// Prove `slot -> value` under `storage_root` with the node bytes private.
pub fn prove_storage_rlp(
    storage_root: &[u8; 32],
    slot: &[u8; 32],
    value: &[u8; 32],
    hashed: &[&[u8]],
) -> Result<RlpProof> {
    if value == &[0u8; 32] {
        return Err(MptError::NotIncluded(0));
    }
    let key = keccak256(slot);
    let trie_value = rlp::encode_bytes(account::minimal(value));
    prove_inclusion_rlp(storage_root, &key, &trie_value, hashed)
}

/// Verify an in-circuit-RLP storage proof for `slot -> value` under `storage_root`.
pub fn verify_storage_rlp(
    proof: &RlpProof,
    storage_root: &[u8; 32],
    slot: &[u8; 32],
    value: &[u8; 32],
) -> std::result::Result<(), RlpError> {
    let key = keccak256(slot);
    let trie_value = rlp::encode_bytes(account::minimal(value));
    verify_inclusion_rlp(proof, storage_root, &key, &trie_value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use eth_trie::{EthTrie, MemoryDB, Trie};
    use std::sync::Arc;

    /// Deepest all-branch storage path (root … parent-of-leaf are branches).
    fn deepest_branch_path(n_entries: u32) -> (Vec<Vec<u8>>, [u8; 32], [u8; 32], [u8; 32]) {
        let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
        let mut slots = Vec::new();
        for s in 0..n_entries {
            let mut slot = [0u8; 32];
            slot[28..32].copy_from_slice(&s.to_be_bytes());
            let word = [(s as u8) | 1; 32];
            trie.insert(&keccak256(&slot), &rlp::encode_bytes(&word)).unwrap();
            slots.push((slot, word));
        }
        let root = trie.root_hash().unwrap().0;
        let all_branch = |p: &[Vec<u8>]| {
            p[..p.len() - 1].iter().all(|n| {
                rlp::decode(n).unwrap().into_list().unwrap().len() == 17
            })
        };
        let (mut best, mut blen, mut bsv) = (Vec::new(), 0, ([0u8; 32], [0u8; 32]));
        for (slot, word) in &slots {
            let p = trie.get_proof(&keccak256(slot)).unwrap();
            if p.len() > blen && all_branch(&p) {
                blen = p.len();
                best = p;
                let mut v = [0u8; 32];
                v.copy_from_slice(word);
                bsv = (*slot, v);
            }
        }
        (best, root, bsv.0, bsv.1)
    }

    #[test]
    fn incircuit_rlp_branch_path_native_root() {
        // Fast check: the in-circuit-RLP chain reproduces the storage root.
        let (full, root, slot, value) = deepest_branch_path(600);
        let hashed: Vec<&[u8]> = full[..full.len() - 1].iter().map(|v| v.as_slice()).collect();
        assert!(hashed.len() >= 2);
        let key = keccak256(&slot);
        let trie_value = rlp::encode_bytes(account::minimal(&value));
        let (node_descs, depth) = descs(&hashed, &key).unwrap();
        let leaf = leaf_binding(&node_descs, &key, depth, &trie_value);

        let chain = build_chain(&node_descs, &key, &leaf);
        let low = chain.circuit.build();
        let val = chain.circuit.eval(&chain.witness_bits(&hashed), low.k);
        for i in 0..32 {
            for j in 0..8 {
                assert_eq!(
                    Circuit::read(&chain.digest[8 * i + j], &val),
                    (root[i] >> j) & 1 == 1,
                    "root digest byte {i} bit {j}"
                );
            }
        }
        assert!(low.r1cs.satisfies(&chain.circuit.witness(&chain.witness_bits(&hashed), &low)));
        eprintln!("in-circuit-RLP native root OK: {} branches", hashed.len());
    }

    #[test]
    fn incircuit_rlp_branch_path_prove_verify() {
        let (full, root, slot, value) = deepest_branch_path(600);
        let hashed: Vec<&[u8]> = full[..full.len() - 1].iter().map(|v| v.as_slice()).collect();

        let proof = prove_storage_rlp(&root, &slot, &value, &hashed).expect("prove");
        verify_storage_rlp(&proof, &root, &slot, &value).expect("verify");

        let mut bad_root = root;
        bad_root[0] ^= 1;
        assert!(verify_storage_rlp(&proof, &bad_root, &slot, &value).is_err(), "wrong root");
        let mut bad_val = value;
        bad_val[31] ^= 1;
        assert!(verify_storage_rlp(&proof, &root, &slot, &bad_val).is_err(), "wrong value");
        let mut bad_slot = slot;
        bad_slot[0] ^= 1;
        assert!(verify_storage_rlp(&proof, &root, &bad_slot, &value).is_err(), "wrong slot");
        eprintln!("in-circuit-RLP prove/verify OK: {} branches (private bytes)", hashed.len());
    }

    #[test]
    fn exclusion_forgery_is_rejected() {
        // SECURITY: an ABSENT slot whose key diverges at an empty branch slot must
        // NOT be provable as mapping to an arbitrary value.
        let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
        for s in 0u32..600 {
            let mut slot = [0u8; 32];
            slot[28..32].copy_from_slice(&s.to_be_bytes());
            trie.insert(&keccak256(&slot), &rlp::encode_bytes(&[(s as u8) | 1; 32])).unwrap();
        }
        let root = trie.root_hash().unwrap().0;

        // Find an absent slot whose exclusion path is all branches ending at an
        // empty on-path slot (Case A).
        let mut found = None;
        for s in 600u32..4000 {
            let mut slot = [0u8; 32];
            slot[28..32].copy_from_slice(&s.to_be_bytes());
            let key = keccak256(&slot);
            let p = trie.get_proof(&key).unwrap();
            if p.iter().all(|n| rlp::decode(n).unwrap().into_list().unwrap().len() == 17) {
                // last node is a branch; check the on-path nibble slot is empty
                let depth = p.len() - 1;
                let nib = (key[depth / 2] >> (4 * (1 - depth % 2))) & 0xf;
                let last = rlp::decode(&p[depth]).unwrap().into_list().unwrap();
                if last[nib as usize].is_empty_bytes() {
                    found = Some((slot, p));
                    break;
                }
            }
        }
        let (absent_slot, exclusion_path) = found.expect("an all-branch empty-slot exclusion path");
        let hashed: Vec<&[u8]> = exclusion_path.iter().map(|v| v.as_slice()).collect();

        // A cheating prover claims the absent slot maps to a nonzero value.
        let forged_value = [0x42u8; 32];
        let attack = prove_storage_rlp(&root, &absent_slot, &forged_value, &hashed)
            .and_then(|proof| {
                verify_storage_rlp(&proof, &root, &absent_slot, &forged_value)
                    .map_err(|_| MptError::NotIncluded(0))
            });
        assert!(attack.is_err(), "SOUNDNESS: exclusion forgery must be rejected");
    }

    #[test]
    fn incircuit_rlp_extension_path() {
        // Two keys sharing a leading byte ⇒ the root is an extension node.
        let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
        let mut by_prefix: std::collections::HashMap<u8, [u8; 32]> = std::collections::HashMap::new();
        let mut pair = None;
        for s in 0u32..4000 {
            let mut slot = [0u8; 32];
            slot[28..32].copy_from_slice(&s.to_be_bytes());
            if let Some(prev) = by_prefix.insert(keccak256(&slot)[0], slot) {
                pair = Some((prev, slot));
                break;
            }
        }
        let (slot_a, slot_b) = pair.expect("shared-prefix pair");
        let val_a = [0xA1u8; 32];
        trie.insert(&keccak256(&slot_a), &rlp::encode_bytes(&val_a)).unwrap();
        trie.insert(&keccak256(&slot_b), &rlp::encode_bytes(&[0xB2u8; 32])).unwrap();
        let root = trie.root_hash().unwrap().0;

        let full = trie.get_proof(&keccak256(&slot_a)).unwrap();
        let hashed: Vec<&[u8]> = full[..full.len() - 1].iter().map(|v| v.as_slice()).collect();
        // Confirm the path really contains an extension node.
        let (node_descs, _) = descs(&hashed, &keccak256(&slot_a)).unwrap();
        assert!(node_descs.iter().any(|d| matches!(d, NodeDesc::Ext { .. })), "want an extension");

        let proof = prove_storage_rlp(&root, &slot_a, &val_a, &hashed).expect("prove");
        verify_storage_rlp(&proof, &root, &slot_a, &val_a).expect("verify");
        let mut bad = val_a;
        bad[0] ^= 1;
        assert!(verify_storage_rlp(&proof, &root, &slot_a, &bad).is_err(), "wrong value");
        eprintln!("in-circuit-RLP prove/verify OK through an extension node ({} nodes)", hashed.len());
    }

    /// One branch node: on-path child `child` (inlined list bytes if `embedded`,
    /// else its 32-byte hash) at slot `nib`, plus one 32-byte sibling.
    fn branch(nib: usize, child: &[u8], embedded: bool, sibling: [u8; 32]) -> Vec<u8> {
        let mut items: Vec<Vec<u8>> = (0..17).map(|_| vec![0x80u8]).collect();
        items[nib] = if embedded { child.to_vec() } else { rlp::encode_bytes(child) };
        items[(nib + 7) % 16] = rlp::encode_bytes(&sibling);
        rlp::encode_list(&items)
    }

    #[test]
    fn incircuit_rlp_inlined_leaf_path() {
        // Depth-9 path whose leaf (value = 1) is < 32 bytes ⇒ inlined into its
        // parent branch; siblings stay private, the leaf is pinned in-circuit.
        let key = keccak256(b"inlined-rlp-leaf-key");
        let nibs = bytes_to_nibbles(&key);
        let depth = 9usize;
        let trie_value = rlp::encode_bytes(&[1u8]); // rlp(1)
        let leaf = native_leaf(&key, depth, &trie_value);
        assert!(leaf.len() < 32, "leaf must be inlinable, got {}", leaf.len());

        let mut nodes_rev: Vec<Vec<u8>> = Vec::new();
        let mut child = leaf.clone();
        let mut embedded = true;
        for d in (0..depth).rev() {
            let sibling = keccak256(format!("sib-{d}").as_bytes());
            let node = branch(nibs[d] as usize, &child, embedded, sibling);
            child = keccak256(&node).to_vec();
            embedded = false;
            nodes_rev.push(node);
        }
        nodes_rev.reverse();
        let root = keccak256(&nodes_rev[0]);
        let hashed: Vec<&[u8]> = nodes_rev.iter().map(|v| v.as_slice()).collect();

        // The last node is detected as a BranchLeaf (inlined on-path leaf).
        let (node_descs, _) = descs(&hashed, &key).unwrap();
        assert!(matches!(node_descs.last(), Some(NodeDesc::BranchLeaf { .. })), "want inlined leaf");

        let proof = prove_inclusion_rlp(&root, &key, &trie_value, &hashed).expect("prove");
        verify_inclusion_rlp(&proof, &root, &key, &trie_value).expect("verify");
        let bad = rlp::encode_bytes(&[2u8]);
        assert!(verify_inclusion_rlp(&proof, &root, &key, &bad).is_err(), "wrong value");
        eprintln!("in-circuit-RLP prove/verify OK with an inlined leaf (depth {depth}, bytes private)");
    }
}
