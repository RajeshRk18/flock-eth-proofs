//! End-to-end **in-circuit Ethereum storage proof** through Flock.
//!
//! Given public `(storage_root, slot, value)` and the root branch's occupancy
//! template, a single [`StorageProof`] attests — with no native trust for any
//! soundness-critical step — that the storage trie maps `slot -> value` under
//! `storage_root`. It is a two-proof composition over ONE commitment to `ẑ`:
//!
//!   * **base** ([`flock_prover::prover::prove`]): `ẑ` satisfies the storage
//!     R1CS, whose output wires compute `keccak256(root_node)` with `leaf_hash`
//!     pinned at child `keccak(slot)[0]` and the sibling hashes as witness.
//!   * **binding** ([`crate::flock_bind`]): the two packed witness words holding
//!     those digest wires equal the two halves of the public `storage_root`.
//!
//! Same commitment ⇒ the `ẑ` that computes the digest is the one whose digest
//! equals `storage_root`. By Keccak collision resistance the sibling witness is
//! forced to the real values, so the real trie genuinely contains our leaf at
//! child `keccak(slot)[0]`, i.e. `slot -> value`. (Branch occupancy is public —
//! a privacy note, not a soundness compromise.)

use flock_prover::challenger::{Challenger, FsChallenger};
use flock_prover::field::F128;
use flock_prover::pcs::{self, BatchOpeningProof, Commitment, PcsParams};
use flock_prover::proof::R1csProof;
use flock_prover::prover::prove;
use flock_prover::verifier::{self, VerifyError};

use crate::flock_bind::{f128_from_16, word_claim, word_point};
use crate::storage_circuit::{StorageCircuit, build_2node};

/// A self-contained in-circuit storage proof.
pub struct StorageProof {
    pub commitment: Commitment,
    pub base: R1csProof,
    pub binding: BatchOpeningProof,
    pub digest_word0: usize,
    pub m: usize,
}

#[derive(Debug)]
pub enum StorageError {
    Base(VerifyError),
    Binding(pcs::VerifyError),
}

fn pcs_params(m: usize) -> PcsParams {
    PcsParams {
        m,
        log_inv_rate: 1,
        log_batch_size: 5,
        profile: Default::default(),
    }
}

/// Build the storage circuit + full witness for a real 2-node path.
fn build(root_node: &[u8], key: &[u8; 32], leaf_hash: &[u8; 32]) -> (StorageCircuit, Vec<F128>, PcsParams, crate::circuit::Lowered) {
    let sc = build_2node(root_node, key, leaf_hash);
    let low = sc.circuit.build();
    let inputs = sc.inputs_from(root_node);
    let z = sc.circuit.witness(&inputs, &low);
    debug_assert!(low.r1cs.satisfies(&z));
    let z_packed = pcs::pack_witness(&z, low.m);
    let params = pcs_params(low.m);
    (sc, z_packed, params, low)
}

/// Prove a 2-node storage statement.
pub fn prove_storage(
    root_node: &[u8],
    key: &[u8; 32],
    leaf_hash: &[u8; 32],
    storage_root: &[u8; 32],
) -> StorageProof {
    let (sc, z_packed, params, low) = build(root_node, key, leaf_hash);

    // One commitment shared by both sub-proofs.
    let (commitment, prover_data) = pcs::commit(&z_packed, &params);

    // Base proof (re-commits internally to the identical commitment).
    let mut ch_base = FsChallenger::new(b"flock-eth-proofs/storage/base");
    let (base, commitment_b, _claim) = prove(&low.r1cs, &z_packed, &params, &mut ch_base);
    assert_eq!(commitment_b.root, commitment.root, "deterministic commitment");

    // Binding proof: the two digest words == the two halves of storage_root.
    let claims = vec![
        word_claim(sc.digest_word0, f128_from_16(&storage_root[0..16]), params.m),
        word_claim(sc.digest_word0 + 1, f128_from_16(&storage_root[16..32]), params.m),
    ];
    let mut ch_bind = FsChallenger::new(b"flock-eth-proofs/storage/bind");
    ch_bind.observe_bytes(&commitment.root);
    let binding = crate::flock_bind::prove_word_claims(
        &z_packed,
        &prover_data,
        &commitment,
        &claims,
        &params,
        &mut ch_bind,
    );

    StorageProof {
        commitment,
        base,
        binding,
        digest_word0: sc.digest_word0,
        m: params.m,
    }
}

/// Verify a storage proof. `root_template` need only agree with the real root
/// node on the framing / leaf-hash bytes (sibling-hash bytes are witness); the
/// verifier reconstructs the identical R1CS from it.
pub fn verify_storage(
    proof: &StorageProof,
    root_template: &[u8],
    key: &[u8; 32],
    leaf_hash: &[u8; 32],
    storage_root: &[u8; 32],
) -> Result<(), StorageError> {
    // Rebuild the identical circuit/R1CS (siblings are free inputs either way).
    let sc = build_2node(root_template, key, leaf_hash);
    let low = sc.circuit.build();
    assert_eq!(low.m, proof.m);
    assert_eq!(sc.digest_word0, proof.digest_word0);

    // 1) Base R1CS proof.
    let mut ch_base = FsChallenger::new(b"flock-eth-proofs/storage/base");
    let lc = low.r1cs.sparse_lincheck_circuit();
    verifier::verify(&low.r1cs, &proof.commitment, &proof.base, &lc, &mut ch_base)
        .map_err(StorageError::Base)?;

    // 2) Digest-word binding to public storage_root.
    let pv = vec![
        (
            word_point(proof.digest_word0, proof.m),
            f128_from_16(&storage_root[0..16]),
        ),
        (
            word_point(proof.digest_word0 + 1, proof.m),
            f128_from_16(&storage_root[16..32]),
        ),
    ];
    let mut ch_bind = FsChallenger::new(b"flock-eth-proofs/storage/bind");
    ch_bind.observe_bytes(&proof.commitment.root);
    crate::flock_bind::verify_word_claims(&proof.commitment, &pv, &proof.binding, &mut ch_bind)
        .map_err(StorageError::Binding)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak256;
    use eth_trie::{EthTrie, MemoryDB, Trie};
    use std::sync::Arc;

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
    fn proves_and_verifies_2node_storage() {
        let (root_node, leaf_node, storage_root, key) = two_node_trie();
        let leaf_hash = keccak256(&leaf_node);

        let proof = prove_storage(&root_node, &key, &leaf_hash, &storage_root);

        // Verifier uses a template with sibling-hash bytes zeroed — proving it
        // does not need the private siblings to rebuild the R1CS.
        let sc = build_2node(&root_node, &key, &leaf_hash);
        let mut template = root_node.clone();
        for &(byte, _bit) in &sc.input_positions {
            template[byte] = 0;
        }

        verify_storage(&proof, &template, &key, &leaf_hash, &storage_root)
            .expect("valid storage proof must verify");

        // A WRONG storage_root must be rejected.
        let mut bad_root = storage_root;
        bad_root[0] ^= 0x01;
        let err = verify_storage(&proof, &template, &key, &leaf_hash, &bad_root);
        assert!(err.is_err(), "wrong storage_root must fail");
    }
}
