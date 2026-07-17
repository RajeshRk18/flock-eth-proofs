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

use crate::account::{self, Account};
use crate::circuit::Circuit;
use crate::error::{MptError, Result};
use crate::flock_bind::{FoldProof, fold_claim, fold_claim_point, fold_prove, fold_verify, root_weights};
use crate::keccak256;
use crate::rlp;
use crate::storage_circuit::{build_inclusion, n_hashed};

/// A self-contained in-circuit MPT inclusion proof (single Ligerito opening).
pub struct InclusionProof {
    pub commitment: Commitment,
    pub zerocheck: flock_prover::zerocheck::ZerocheckProof,
    pub lincheck: flock_prover::lincheck::LincheckProof,
    pub fold: FoldProof,
    pub pcs_open: BatchOpeningProofLigerito,
    pub digest_word0: usize,
    pub m: usize,
    /// The hashed nodes (siblings zeroed) — public structural data the verifier
    /// rebuilds the circuit from. Authenticated by the root binding: any deviation
    /// from the real trie nodes breaks the hash chain.
    pub templates: Vec<Vec<u8>>,
}

#[derive(Debug)]
pub enum StorageError {
    /// The path/statement is not a valid inclusion (see [`MptError`]).
    Mpt(MptError),
    Core(VerifyError),
    Fold(String),
    Pcs(pcs::VerifyError),
}

impl From<MptError> for StorageError {
    fn from(e: MptError) -> Self {
        StorageError::Mpt(e)
    }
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
fn absorb_statement<Ch: Challenger>(ch: &mut Ch, root: &[u8; 32], key: &[u8; 32], trie_value: &[u8]) {
    ch.observe_label(b"flock-eth-proofs/mpt-inclusion-v1");
    ch.observe_bytes(root);
    ch.observe_bytes(key);
    ch.observe_bytes(trie_value);
}

fn x_outer_full(p: &QuirkyPoint) -> Vec<F128> {
    let mut v = Vec::with_capacity(p.x_inner_rest.len() + p.x_outer.len());
    v.extend_from_slice(&p.x_inner_rest);
    v.extend_from_slice(&p.x_outer);
    v
}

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
    for i in 0..32 {
        for j in 0..8 {
            if Circuit::read(&sc.digest[8 * i + j], &val) != ((root[i] >> j) & 1 == 1) {
                return Err(MptError::LeafMismatch);
            }
        }
    }

    let z = sc.circuit.witness(&inputs, &low);
    debug_assert!(low.r1cs.satisfies(&z));
    let z_packed = pcs::pack_witness(&z, low.m);
    let params = pcs_params(low.m);
    let r1cs = &low.r1cs;

    let mut ch = FsChallenger::new(b"flock-eth-proofs/mpt-inclusion");
    absorb_statement(&mut ch, root, key, trie_value); // #5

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

    // #3+#4 — fold the two root-digest words against the `root` halves.
    let w0 = sc.digest_word0;
    let g = [core.z_packed[w0], core.z_packed[w0 + 1]];
    let rho = ch.sample_f128();
    let (w, _rhs) = root_weights(rho, root);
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

    // Templates: hashed nodes with sibling bytes zeroed (public, authenticated).
    let mut templates: Vec<Vec<u8>> = hashed.iter().map(|n| n.to_vec()).collect();
    for &(ni, byte, _bit) in &sc.input_positions {
        templates[ni][byte] = 0;
    }

    Ok(InclusionProof {
        commitment: core.commitment,
        zerocheck: core.zc_proof,
        lincheck: core.lc_proof,
        fold,
        pcs_open,
        digest_word0: w0,
        m: params.m,
        templates,
    })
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
    if low.m != proof.m || sc.digest_word0 != proof.digest_word0 {
        return Err(StorageError::Fold("circuit shape mismatch".into()));
    }
    let r1cs = &low.r1cs;
    let params = pcs_params(low.m);

    let mut ch = FsChallenger::new(b"flock-eth-proofs/mpt-inclusion");
    absorb_statement(&mut ch, root, key, trie_value); // #5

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
    let (w, rhs) = root_weights(rho, root);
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
    prove_inclusion(&storage_root, &key, &trie_value, &full_proof[..k])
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
    prove_inclusion(&state_root, &key, &trie_value, &full_proof[..k])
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
