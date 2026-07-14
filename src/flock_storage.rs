//! End-to-end **in-circuit Ethereum storage proof** through Flock — single-open,
//! Ligerito, folded binding.
//!
//! One [`StorageProof`] attests, from public `(storage_root, slot, value)`, that
//! the storage trie maps `slot -> value` under `storage_root`, with no native
//! trust for any soundness-critical step. It adopts the sound-glue architecture:
//!
//!   #5  `absorb_statement` — bind public inputs into Fiat–Shamir first.
//!   #1  `prove_fast_core`  — base R1CS (commit/zerocheck/lincheck), NO open yet.
//!   #3  fold the 256-bit digest region (its 2 packed words) to one scalar.
//!   #4  ρ-combine the two word-equalities + a degree-2 sumcheck → one claim.
//!   #1+#2  one Ligerito mixed-open covering the base ab/c claims AND that claim.
//!
//! The digest wires compute `keccak256(root_node)` with `leaf_hash` pinned at
//! child `keccak(slot)[0]` and the sibling hashes as witness; binding the digest
//! to `storage_root` closes the proof (collision resistance forces the siblings).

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

use crate::flock_bind::{FoldProof, fold_claim, fold_claim_point, fold_prove, fold_verify, root_weights};
use crate::storage_circuit::build_2node;

/// A self-contained in-circuit storage proof (single Ligerito opening).
pub struct StorageProof {
    pub commitment: Commitment,
    pub zerocheck: flock_prover::zerocheck::ZerocheckProof,
    pub lincheck: flock_prover::lincheck::LincheckProof,
    pub fold: FoldProof,
    pub pcs_open: BatchOpeningProofLigerito,
    pub digest_word0: usize,
    pub m: usize,
}

#[derive(Debug)]
pub enum StorageError {
    Core(VerifyError),
    Fold(String),
    Pcs(pcs::VerifyError),
}

const PROFILE: LigeritoProfile = LigeritoProfile::Fast;

fn pcs_params(m: usize) -> PcsParams {
    PcsParams {
        m,
        log_inv_rate: 1,
        log_batch_size: 6, // must match Ligerito config initial_k
        profile: PROFILE,
    }
}

/// #5 — bind the public statement into the transcript before any challenge.
fn absorb_statement<Ch: Challenger>(ch: &mut Ch, storage_root: &[u8; 32], key: &[u8; 32]) {
    ch.observe_label(b"flock-eth-proofs/storage-statement-v0");
    ch.observe_bytes(storage_root);
    ch.observe_bytes(key);
}

fn x_outer_full(p: &QuirkyPoint) -> Vec<F128> {
    let mut v = Vec::with_capacity(p.x_inner_rest.len() + p.x_outer.len());
    v.extend_from_slice(&p.x_inner_rest);
    v.extend_from_slice(&p.x_outer);
    v
}

/// Prove a 2-node storage statement.
pub fn prove_storage(
    root_node: &[u8],
    key: &[u8; 32],
    leaf_hash: &[u8; 32],
    storage_root: &[u8; 32],
) -> StorageProof {
    let sc = build_2node(root_node, key, leaf_hash);
    let low = sc.circuit.build_min_m(22); // Ligerito needs m >= 22
    let inputs = sc.inputs_from(root_node);
    let z = sc.circuit.witness(&inputs, &low);
    debug_assert!(low.r1cs.satisfies(&z));
    let z_packed = pcs::pack_witness(&z, low.m);
    let params = pcs_params(low.m);
    let r1cs = &low.r1cs;

    let mut ch = FsChallenger::new(b"flock-eth-proofs/storage");
    absorb_statement(&mut ch, storage_root, key); // #5

    // #1 — base R1CS, stop before the open.
    let a_packed = r1cs.apply_a_packed(&z_packed);
    let b_packed = r1cs.apply_b_packed(&z_packed);
    let z_lc = pack_z_lincheck_from_packed(&z_packed, r1cs.m, r1cs.k_log);
    let core = prove_fast_core(
        r1cs,
        &params,
        z_packed,
        a_packed,
        b_packed,
        z_lc,
        r1cs.csc_lincheck_circuit(),
        &mut ch,
    );

    // #3+#4 — fold the two digest words against the storage_root halves.
    let w0 = sc.digest_word0;
    let g = [core.z_packed[w0], core.z_packed[w0 + 1]];
    let rho = ch.sample_f128();
    let (w, _rhs) = root_weights(rho, storage_root);
    let (fold, r) = fold_prove(w, g, &mut ch);
    let extra = fold_claim(w0, r, fold.g_at_point, params.m);

    // #1+#2 — single Ligerito mixed-open: base ab/c claims + the fold claim.
    let ab_x = x_outer_full(&core.ab.point);
    let c_x = x_outer_full(&core.c.point);
    let pre_ab: Option<&[F128]> = core.s_hat_v_ab.as_deref();
    let pre_c: Option<&[F128]> = Some(core.s_hat_v_c.as_slice());
    let padding = PaddingSpec::dense(params.m);
    let lig_config =
        pcs::ligerito::prover_config_for(params.m - pcs::LOG_PACKING, params.log_batch_size, PROFILE)
            .expect("ligerito prover config");
    let pcs_open = pcs::open_batch_mixed_ligerito_with_precomputed_s_hat_v(
        core.z_packed,
        &core.prover_data,
        &core.commitment,
        &[ab_x.as_slice(), c_x.as_slice()],
        &[pre_ab, pre_c],
        std::slice::from_ref(&extra),
        &padding,
        &lig_config,
        &mut ch,
    );

    StorageProof {
        commitment: core.commitment,
        zerocheck: core.zc_proof,
        lincheck: core.lc_proof,
        fold,
        pcs_open,
        digest_word0: w0,
        m: params.m,
    }
}

/// Verify a storage proof. `root_template` need only agree with the real root
/// node on framing/leaf-hash bytes (siblings are witness).
pub fn verify_storage(
    proof: &StorageProof,
    root_template: &[u8],
    key: &[u8; 32],
    leaf_hash: &[u8; 32],
    storage_root: &[u8; 32],
) -> Result<(), StorageError> {
    let sc = build_2node(root_template, key, leaf_hash);
    let low = sc.circuit.build_min_m(22);
    assert_eq!(low.m, proof.m);
    assert_eq!(sc.digest_word0, proof.digest_word0);
    let r1cs = &low.r1cs;
    let params = pcs_params(low.m);

    let mut ch = FsChallenger::new(b"flock-eth-proofs/storage");
    absorb_statement(&mut ch, storage_root, key); // #5

    // #1 — base R1CS verify (no open).
    let (ab, c) = verifier::verify_core(
        r1cs,
        &proof.zerocheck,
        &proof.lincheck,
        &proof.commitment,
        r1cs.csc_lincheck_circuit(),
        &mut ch,
    )
    .map_err(StorageError::Core)?;

    // #3+#4 — recover the fold point + final claim.
    let rho = ch.sample_f128();
    let (w, rhs) = root_weights(rho, storage_root);
    let r = fold_verify(&proof.fold, w, rhs, &mut ch).map_err(StorageError::Fold)?;
    let claim_pt = fold_claim_point(proof.digest_word0, r, proof.m);
    let pd = PackedDirectClaimRef {
        point: &claim_pt,
        value: proof.fold.g_at_point,
    };

    // #1+#2 — single Ligerito mixed-open verify.
    let ab_x = x_outer_full(&ab.point);
    let c_x = x_outer_full(&c.point);
    let v_config = pcs::ligerito::verifier_config_for(
        params.m - pcs::LOG_PACKING,
        params.log_batch_size,
        PROFILE,
    )
    .expect("ligerito verifier config");
    pcs::verify_opening_batch_ligerito_mixed(
        &proof.commitment,
        &[ab.value, c.value],
        &[ab.point.z_skip, c.point.z_skip],
        &[ab_x.as_slice(), c_x.as_slice()],
        std::slice::from_ref(&pd),
        &proof.pcs_open,
        &v_config,
        &mut ch,
    )
    .map_err(StorageError::Pcs)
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

        // Verifier rebuilds the R1CS from a template with siblings zeroed.
        let sc = build_2node(&root_node, &key, &leaf_hash);
        let mut template = root_node.clone();
        for &(byte, _bit) in &sc.input_positions {
            template[byte] = 0;
        }
        verify_storage(&proof, &template, &key, &leaf_hash, &storage_root)
            .expect("valid storage proof must verify");

        let mut bad = storage_root;
        bad[0] ^= 0x01;
        assert!(
            verify_storage(&proof, &template, &key, &leaf_hash, &bad).is_err(),
            "wrong storage_root must fail"
        );
    }
}
