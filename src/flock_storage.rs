//! End-to-end **in-circuit Ethereum MPT inclusion proof** through Flock —
//! single-open, Ligerito, folded binding. Covers storage *and* account (state)
//! proofs via one generic core.
//!
//! One [`InclusionProof`] attests, from a public `(root, key, trie_value)`, that
//! the trie under `root` maps `key` to `trie_value`, with no native trust for any
//! soundness-critical step. It adopts the sound-glue architecture:
//!
//!   #5  `absorb_statement` — bind the public statement into Fiat–Shamir first.
//!   #1  `prove_fast_core`  — base R1CS (commit/zerocheck/lincheck), NO open yet.
//!   #3  fold the 256-bit root-digest region (its 2 packed words) to one scalar.
//!   #4  ρ-combine the two word-equalities + a degree-2 sumcheck → one claim.
//!   #1+#2  one Ligerito mixed-open covering the base ab/c claims AND that claim.
//!
//! The circuit hashes each node with its on-path child wired to the child's own
//! in-circuit digest (the leaf reconstructed from `(key, value)` is pinned at the
//! deepest node), and binds only the ROOT digest to `root`. The nibble routing,
//! extension partial-path checks, and leaf reconstruction are done natively over
//! the node framing — which the root binding forces equal to the real trie nodes,
//! so those native checks are checking the real trie (see [`crate::storage_circuit`]).

use crate::account::{self, Account};
use crate::circuit::Circuit;
use crate::error::{MptError, Result};
use crate::flock_bind::{BoundProof, ProofError, prove_bound, verify_bound};
use crate::keccak256;
use crate::rlp;
use crate::storage_circuit::{build_inclusion, n_hashed};

/// Domain separator for the native-RLP prover's Fiat–Shamir transcript.
const DOMAIN: &[u8] = b"flock-eth-proofs/native-inclusion";

/// A native-RLP MPT inclusion proof: the proving frame plus the public templates.
pub struct InclusionProof {
    pub bound: BoundProof,
    /// The hashed nodes (siblings zeroed) — public structural data the verifier
    /// rebuilds the circuit from. Authenticated by the root binding.
    pub templates: Vec<Vec<u8>>,
}

/// Stable error name for callers.
pub use crate::flock_bind::ProofError as StorageError;

/// Prove `trie[root]` maps `key` to `trie_value`, given the hashed path nodes
/// `hashed = [root, …, parent-of-leaf]` (the leaf is reconstructed natively).
pub fn prove_inclusion(
    root: &[u8; 32],
    key: &[u8; 32],
    trie_value: &[u8],
    hashed: &[&[u8]],
) -> Result<InclusionProof> {
    let sc = build_inclusion(hashed, key, trie_value)?;
    let low = sc.circuit.build_min_m(22); // Ligerito needs m >= 22
    let inputs = sc.inputs_from_path(hashed);

    // Prover-side guard: with the real siblings the in-circuit root digest must
    // equal the claimed root — else the (key,value,root) statement is false.
    let val = sc.circuit.eval(&inputs, low.k);
    for (i, &ri) in root.iter().enumerate() {
        for j in 0..8 {
            if Circuit::read(&sc.digest[8 * i + j], &val) != ((ri >> j) & 1 == 1) {
                return Err(MptError::LeafMismatch);
            }
        }
    }

    let z = sc.circuit.witness(&inputs, &low);
    debug_assert!(low.r1cs.satisfies(&z));
    let bound = prove_bound(&low, sc.digest_word0, &z, DOMAIN, root, key, trie_value);

    // Templates: hashed nodes with sibling bytes zeroed (public, authenticated).
    let mut templates: Vec<Vec<u8>> = hashed.iter().map(|n| n.to_vec()).collect();
    for &(ni, byte, _bit) in &sc.input_positions {
        templates[ni][byte] = 0;
    }
    Ok(InclusionProof { bound, templates })
}

/// Verify an inclusion proof. The verifier **re-derives** the whole plan (offsets,
/// depth, leaf) from the public templates + `(key, trie_value)` — it trusts no
/// prover-supplied offset and no opaque leaf hash.
pub fn verify_inclusion(
    proof: &InclusionProof,
    root: &[u8; 32],
    key: &[u8; 32],
    trie_value: &[u8],
) -> std::result::Result<(), StorageError> {
    let templates: Vec<&[u8]> = proof.templates.iter().map(|v| v.as_slice()).collect();
    let sc = build_inclusion(&templates, key, trie_value)?;
    let low = sc.circuit.build_min_m(22);
    if low.m != proof.bound.m || sc.digest_word0 != proof.bound.digest_word0 {
        return Err(ProofError::Shape("circuit shape mismatch".into()));
    }
    verify_bound(&low, &proof.bound, DOMAIN, root, key, trie_value)
}

// ---------------------------------------------------------------------------
// Storage + account wrappers over the generic core.
// ---------------------------------------------------------------------------

/// The RLP value a storage trie stores for `value` — `rlp(value-minimal-BE)`.
fn storage_trie_value(value: &[u8; 32]) -> Vec<u8> {
    rlp::encode_bytes(account::minimal(value))
}

/// Prove that `slot -> value` under `storage_root`, from the slot's full
/// `eth_getProof` path `[root, …, leaf]`.
pub fn prove_storage(
    storage_root: &[u8; 32],
    slot: &[u8; 32],
    value: &[u8; 32],
    full_proof: &[&[u8]],
) -> Result<InclusionProof> {
    if value == &[0u8; 32] {
        return Err(MptError::NotIncluded(0)); // zero slot ⇒ absent, nothing to include
    }
    let key = keccak256(slot);
    let trie_value = storage_trie_value(value);
    let k = n_hashed(full_proof)?;
    prove_inclusion(storage_root, &key, &trie_value, &full_proof[..k])
}

/// Verify a storage inclusion proof for `slot -> value` under `storage_root`.
pub fn verify_storage(
    proof: &InclusionProof,
    storage_root: &[u8; 32],
    slot: &[u8; 32],
    value: &[u8; 32],
) -> std::result::Result<(), StorageError> {
    let key = keccak256(slot);
    let trie_value = storage_trie_value(value);
    verify_inclusion(proof, storage_root, &key, &trie_value)
}

/// Prove that `address -> account` under `state_root`, from the address's full
/// account `eth_getProof` path.
pub fn prove_account(
    state_root: &[u8; 32],
    address: &[u8; 20],
    acct: &Account,
    full_proof: &[&[u8]],
) -> Result<InclusionProof> {
    let key = keccak256(address);
    let trie_value = account::encode_account(acct);
    let k = n_hashed(full_proof)?;
    prove_inclusion(state_root, &key, &trie_value, &full_proof[..k])
}

/// Verify an account inclusion proof for `address -> account` under `state_root`.
pub fn verify_account(
    proof: &InclusionProof,
    state_root: &[u8; 32],
    address: &[u8; 20],
    acct: &Account,
) -> std::result::Result<(), StorageError> {
    let key = keccak256(address);
    let trie_value = account::encode_account(acct);
    verify_inclusion(proof, state_root, &key, &trie_value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use eth_trie::{EthTrie, MemoryDB, Trie};
    use std::sync::Arc;

    /// Build a storage trie with many entries and return the DEEPEST proof:
    /// (full proof nodes `[root, …, leaf]`, storage_root, slot, value).
    fn deepest_storage(n_entries: u32) -> (Vec<Vec<u8>>, [u8; 32], [u8; 32], [u8; 32]) {
        let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
        let mut slots = Vec::new();
        for s in 0..n_entries {
            let mut slot = [0u8; 32];
            slot[28..32].copy_from_slice(&s.to_be_bytes());
            let key = keccak256(&slot);
            let word = [(s as u8) | 1; 32];
            trie.insert(&key, &rlp::encode_bytes(&word)).unwrap();
            slots.push((slot, word));
        }
        let root = trie.root_hash().unwrap().0;
        let clean = |p: &[Vec<u8>]| -> bool {
            (0..p.len() - 1)
                .all(|i| crate::storage_circuit::hash_regions_contains(&p[i], &keccak256(&p[i + 1])))
        };
        let (mut best, mut best_len, mut best_sv) = (Vec::new(), 0, ([0u8; 32], [0u8; 32]));
        for (slot, word) in &slots {
            let p = trie.get_proof(&keccak256(slot)).unwrap();
            if p.len() > best_len && clean(&p) {
                best_len = p.len();
                best = p;
                let mut value = [0u8; 32];
                value.copy_from_slice(word);
                best_sv = (*slot, value);
            }
        }
        (best, root, best_sv.0, best_sv.1)
    }

    fn as_slices(v: &[Vec<u8>]) -> Vec<&[u8]> {
        v.iter().map(|x| x.as_slice()).collect()
    }

    #[test]
    fn proves_and_verifies_multinode_storage() {
        let (full, storage_root, slot, value) = deepest_storage(600);
        let refs = as_slices(&full);
        let hashed = super::n_hashed(&refs).unwrap();
        assert!(hashed >= 2, "want a multi-node path, got {hashed}");

        let proof = prove_storage(&storage_root, &slot, &value, &refs).expect("prove");
        verify_storage(&proof, &storage_root, &slot, &value).expect("verify");

        // Soundness: wrong root, wrong value, wrong slot each rejected.
        let mut bad_root = storage_root;
        bad_root[0] ^= 1;
        assert!(verify_storage(&proof, &bad_root, &slot, &value).is_err(), "wrong root");
        let mut bad_val = value;
        bad_val[31] ^= 1;
        assert!(verify_storage(&proof, &storage_root, &slot, &bad_val).is_err(), "wrong value");
        let mut bad_slot = slot;
        bad_slot[0] ^= 1;
        assert!(verify_storage(&proof, &storage_root, &bad_slot, &value).is_err(), "wrong slot");

        eprintln!("multi-node storage: {hashed} hashed nodes + leaf");
    }
}
