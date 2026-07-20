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
use crate::keccak_circuit::keccak256_full;
use crate::nibbles::bytes_to_nibbles;
use crate::rlp;
use crate::rlp_circuit::{branch_payload_start, const_bytes, scan_branch, wire_child_message};
use crate::storage_circuit::native_leaf;

/// Byte-major reorder of keccak output wires (lane `(b/8)*64+8*(b%8)+bit` →
/// index `8*byte+bit`).
fn byte_major(raw: &[Lin]) -> Vec<Lin> {
    (0..32)
        .flat_map(|b| (0..8).map(move |j| (b, j)))
        .map(|(b, j)| raw[(b / 8) * 64 + 8 * (b % 8) + j].clone())
        .collect()
}

/// A built all-branch inclusion circuit (node bytes are the witness inputs).
pub struct BranchChain {
    pub circuit: Circuit,
    /// Root digest wires, byte-major, in a 256-aligned 2-word region.
    pub digest: Vec<Lin>,
    pub digest_word0: usize,
    node_lens: Vec<usize>,
}

/// Build the in-circuit-RLP chain for branch nodes `[root, …, parent-of-leaf]`.
/// `nibbles[i]` (the public key nibble at depth `i`) selects each on-path child;
/// the deepest node's child is the public `leaf_hash`.
pub fn build_branch_chain(
    node_lens: &[usize],
    payload_starts: &[usize],
    nibbles: &[usize],
    leaf_hash: &[u8; 32],
) -> BranchChain {
    let n = node_lens.len();
    let mut c = Circuit::new();
    let mut digests: Vec<Vec<Lin>> = vec![Vec::new(); n]; // byte-major, deepest first

    for i in (0..n).rev() {
        let len = node_lens[i];
        let nb: Vec<Lin> = (0..len * 8).map(|_| c.input()).collect();
        let scan = scan_branch(&mut c, &nb, payload_starts[i], len - payload_starts[i]);
        let child: Vec<Vec<Lin>> = if i + 1 == n {
            const_bytes(leaf_hash)
        } else {
            (0..32)
                .map(|b| (0..8).map(|j| digests[i + 1][8 * b + j].clone()).collect())
                .collect()
        };
        let msg = wire_child_message(&mut c, &nb, &scan, payload_starts[i], len, nibbles[i], &child);
        let raw = keccak256_full(&mut c, &msg, len);
        digests[i] = byte_major(&raw);
    }

    // Root digest → 256-aligned 2-word region for the folded binding.
    while c.width() % 256 != 0 {
        c.and(&Circuit::one(), &Circuit::one());
    }
    let digest_word0 = c.width() / 128;
    let one = Circuit::one();
    let digest: Vec<Lin> = digests[0].iter().map(|l| c.and(l, &one)).collect();

    BranchChain {
        circuit: c,
        digest,
        digest_word0,
        node_lens: node_lens.to_vec(),
    }
}

impl BranchChain {
    /// The witness (node bytes, deepest-first, matching input allocation order).
    pub fn witness_bits(&self, nodes: &[&[u8]]) -> Vec<bool> {
        let n = self.node_lens.len();
        let mut v = Vec::new();
        for i in (0..n).rev() {
            for &byte in nodes[i] {
                for j in 0..8 {
                    v.push((byte >> j) & 1 == 1);
                }
            }
        }
        v
    }
}

// --- flock proving plumbing (mirrors flock_storage) ---

#[derive(Debug)]
pub enum RlpError {
    Mpt(MptError),
    Core(VerifyError),
    Fold(String),
    Pcs(pcs::VerifyError),
    Shape(String),
}
impl From<MptError> for RlpError {
    fn from(e: MptError) -> Self {
        RlpError::Mpt(e)
    }
}

const PROFILE: LigeritoProfile = LigeritoProfile::Fast;

fn pcs_params(m: usize) -> PcsParams {
    PcsParams { m, log_inv_rate: 1, log_batch_size: 6, profile: PROFILE }
}

fn absorb_statement<Ch: Challenger>(ch: &mut Ch, root: &[u8; 32], key: &[u8; 32], value: &[u8; 32]) {
    ch.observe_label(b"flock-eth-proofs/rlp-inclusion-v1");
    ch.observe_bytes(root);
    ch.observe_bytes(key);
    ch.observe_bytes(value);
}

fn x_outer_full(p: &QuirkyPoint) -> Vec<F128> {
    let mut v = Vec::with_capacity(p.x_inner_rest.len() + p.x_outer.len());
    v.extend_from_slice(&p.x_inner_rest);
    v.extend_from_slice(&p.x_outer);
    v
}

/// A self-contained in-circuit-RLP storage proof. Carries the public node
/// structure (lengths) the verifier rebuilds the circuit from — **not** the bytes.
pub struct RlpProof {
    pub commitment: Commitment,
    pub zerocheck: flock_prover::zerocheck::ZerocheckProof,
    pub lincheck: flock_prover::lincheck::LincheckProof,
    pub fold: FoldProof,
    pub pcs_open: BatchOpeningProofLigerito,
    pub digest_word0: usize,
    pub m: usize,
    pub node_lens: Vec<usize>,
    pub payload_starts: Vec<usize>,
}

/// Public structure of an all-branch path, derived from the (public) key.
fn structure(hashed: &[&[u8]], key: &[u8; 32]) -> Result<(Vec<usize>, Vec<usize>, Vec<usize>, usize)> {
    let nibbles = bytes_to_nibbles(key);
    let mut lens = Vec::new();
    let mut starts = Vec::new();
    let mut nibs = Vec::new();
    for (i, &node) in hashed.iter().enumerate() {
        let items = rlp::decode(node)?.into_list()?;
        if items.len() != 17 {
            return Err(MptError::Unsupported(i, "v1 handles all-branch paths".into()));
        }
        lens.push(node.len());
        starts.push(branch_payload_start(node));
        nibs.push(nibbles[i] as usize);
    }
    Ok((lens, starts, nibs, hashed.len()))
}

/// Prove `slot -> value` under `storage_root` with the node bytes private.
/// `hashed` are the branch nodes `[root, …, parent-of-leaf]`.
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
    let (node_lens, payload_starts, nibbles, depth) = structure(hashed, &key)?;
    let leaf_hash = keccak256(&native_leaf(&key, depth, &trie_value));

    let chain = build_branch_chain(&node_lens, &payload_starts, &nibbles, &leaf_hash);
    let low = chain.circuit.build_min_m(22);
    let z = {
        // witness = node bytes replicated across blocks (via Circuit::witness).
        let inputs = chain.witness_bits(hashed);
        chain.circuit.witness(&inputs, &low)
    };
    debug_assert!(low.r1cs.satisfies(&z));

    let z_packed = pcs::pack_witness(&z, low.m);
    let params = pcs_params(low.m);
    let r1cs = &low.r1cs;

    let mut ch = FsChallenger::new(b"flock-eth-proofs/rlp-inclusion");
    absorb_statement(&mut ch, storage_root, &key, value);

    let a_packed = r1cs.apply_a_packed(&z_packed);
    let b_packed = r1cs.apply_b_packed(&z_packed);
    let z_lc = pack_z_lincheck_from_packed(&z_packed, r1cs.m, r1cs.k_log);
    let core = prove_fast_core(
        r1cs, &params, z_packed, a_packed, b_packed, z_lc,
        r1cs.csc_lincheck_circuit(), &mut ch,
    );

    let w0 = chain.digest_word0;
    let g = [core.z_packed[w0], core.z_packed[w0 + 1]];
    let rho = ch.sample_f128();
    let (w, _rhs) = root_weights(rho, storage_root);
    let (fold, r) = fold_prove(w, g, &mut ch);
    let extra = fold_claim(w0, r, fold.g_at_point, params.m);

    let ab_x = x_outer_full(&core.ab.point);
    let c_x = x_outer_full(&core.c.point);
    let pre_ab: Option<&[F128]> = core.s_hat_v_ab.as_deref();
    let pre_c: Option<&[F128]> = Some(core.s_hat_v_c.as_slice());
    let padding = PaddingSpec::dense(params.m);
    let lig_config =
        pcs::ligerito::prover_config_for(params.m - pcs::LOG_PACKING, params.log_batch_size, PROFILE)
            .expect("ligerito prover config");
    let pcs_open = pcs::open_batch_mixed_ligerito_with_precomputed_s_hat_v(
        core.z_packed, &core.prover_data, &core.commitment,
        &[ab_x.as_slice(), c_x.as_slice()], &[pre_ab, pre_c],
        std::slice::from_ref(&extra), &padding, &lig_config, &mut ch,
    );

    Ok(RlpProof {
        commitment: core.commitment,
        zerocheck: core.zc_proof,
        lincheck: core.lc_proof,
        fold,
        pcs_open,
        digest_word0: w0,
        m: params.m,
        node_lens,
        payload_starts,
    })
}

/// Verify an in-circuit-RLP storage proof. The verifier rebuilds the circuit from
/// the public `(node_lens, payload_starts)` + key + value — never the node bytes.
pub fn verify_storage_rlp(
    proof: &RlpProof,
    storage_root: &[u8; 32],
    slot: &[u8; 32],
    value: &[u8; 32],
) -> std::result::Result<(), RlpError> {
    let key = keccak256(slot);
    let trie_value = rlp::encode_bytes(account::minimal(value));
    let depth = proof.node_lens.len();
    let leaf_hash = keccak256(&native_leaf(&key, depth, &trie_value));
    let nibbles: Vec<usize> = bytes_to_nibbles(&key)[..depth].iter().map(|&x| x as usize).collect();

    let chain = build_branch_chain(&proof.node_lens, &proof.payload_starts, &nibbles, &leaf_hash);
    let low = chain.circuit.build_min_m(22);
    if low.m != proof.m || chain.digest_word0 != proof.digest_word0 {
        return Err(RlpError::Shape("circuit shape mismatch".into()));
    }
    let r1cs = &low.r1cs;
    let params = pcs_params(low.m);

    let mut ch = FsChallenger::new(b"flock-eth-proofs/rlp-inclusion");
    absorb_statement(&mut ch, storage_root, &key, value);

    let (ab, c) = verifier::verify_core(
        r1cs, &proof.zerocheck, &proof.lincheck, &proof.commitment,
        r1cs.csc_lincheck_circuit(), &mut ch,
    )
    .map_err(RlpError::Core)?;

    let rho = ch.sample_f128();
    let (w, rhs) = root_weights(rho, storage_root);
    let r = fold_verify(&proof.fold, w, rhs, &mut ch).map_err(RlpError::Fold)?;
    let claim_pt = fold_claim_point(proof.digest_word0, r, proof.m);
    let pd = PackedDirectClaimRef { point: &claim_pt, value: proof.fold.g_at_point };

    let ab_x = x_outer_full(&ab.point);
    let c_x = x_outer_full(&c.point);
    let v_config = pcs::ligerito::verifier_config_for(
        params.m - pcs::LOG_PACKING, params.log_batch_size, PROFILE,
    )
    .expect("ligerito verifier config");
    pcs::verify_opening_batch_ligerito_mixed(
        &proof.commitment, &[ab.value, c.value],
        &[ab.point.z_skip, c.point.z_skip], &[ab_x.as_slice(), c_x.as_slice()],
        std::slice::from_ref(&pd), &proof.pcs_open, &v_config, &mut ch,
    )
    .map_err(RlpError::Pcs)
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
        let (lens, starts, nibs, depth) = structure(&hashed, &key).unwrap();
        let leaf_hash = keccak256(&native_leaf(&key, depth, &trie_value));

        let chain = build_branch_chain(&lens, &starts, &nibs, &leaf_hash);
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
}
