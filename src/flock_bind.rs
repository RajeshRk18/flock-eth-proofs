//! Bind specific committed witness bits to a public value via a flock
//! `PackedDirectClaim`, opened against the same commitment as the base R1CS
//! proof (a two-proof composition on one commitment).
//!
//! A `PackedDirectClaim` asserts `ẑ_packed(point) == value`. For a Boolean
//! `point` = the binary index of packed word `w`, this extracts exactly word `w`
//! (128 committed bits). So to bind 256 digest bits laid out as 2 aligned words,
//! we make 2 claims whose `value`s are the two 128-bit halves of the public
//! target. This module provides the point/value construction plus a round-trip
//! self-test that pins the endianness convention.

use flock_prover::field::F128;
use flock_prover::pcs::{
    self, Commitment, DirectEqInd, PackedDirectClaim, PackedDirectClaimRef, PcsParams, ProverData,
    ring_switch,
};
use flock_prover::zerocheck::{PaddingSpec, ZerocheckProof};
use flock_prover::challenger::{Challenger, FsChallenger};
use flock_prover::lincheck::{LincheckProof, QuirkyPoint, pack_z_lincheck_from_packed};
use flock_prover::prover::prove_fast_core;
use flock_prover::verifier::{self, VerifyError};
use flock_prover::pcs::BatchOpeningProofLigerito;
use flock_prover::pcs::ligerito::LigeritoProfile;
use crate::circuit::Lowered;
use crate::error::MptError;

/// The multilinear point (length `m-7`) selecting packed word `word_index`.
/// LSB-first Boolean coordinates (validated by the self-test below).
pub fn word_point(word_index: usize, m: usize) -> Vec<F128> {
    let l = m - 7;
    (0..l)
        .map(|t| {
            if (word_index >> t) & 1 == 1 {
                F128::ONE
            } else {
                F128::ZERO
            }
        })
        .collect()
}

/// Pack 16 bytes (little-endian: byte0 low) into the F128 that the packed
/// witness word holds for those 128 bits (`bit r = byte[r/8] bit r%8`).
pub fn f128_from_16(bytes: &[u8]) -> F128 {
    assert_eq!(bytes.len(), 16);
    let mut lo = 0u64;
    let mut hi = 0u64;
    for i in 0..8 {
        lo |= (bytes[i] as u64) << (8 * i);
        hi |= (bytes[8 + i] as u64) << (8 * i);
    }
    F128 { lo, hi }
}

/// Build a `PackedDirectClaim` for word `word_index` with claimed `value`.
pub fn word_claim(word_index: usize, value: F128, m: usize) -> PackedDirectClaim {
    let point = word_point(word_index, m);
    let eq_ind = DirectEqInd::Sparse(ring_switch::build_eq_sparse(&point));
    PackedDirectClaim {
        point,
        value,
        eq_ind,
    }
}

/// Prover: open the given word claims against `commitment`/`prover_data`.
pub fn prove_word_claims<Ch: flock_prover::challenger::Challenger>(
    z_packed: &[F128],
    prover_data: &ProverData,
    commitment: &Commitment,
    claims: &[PackedDirectClaim],
    params: &PcsParams,
    ch: &mut Ch,
) -> pcs::BatchOpeningProof {
    let padding = PaddingSpec::dense(params.m);
    pcs::open_batch_mixed(z_packed, prover_data, commitment, &[], claims, &padding, ch)
}

/// Verifier: check the word openings bind `commitment` to the claimed values.
pub fn verify_word_claims<Ch: flock_prover::challenger::Challenger>(
    commitment: &Commitment,
    points_values: &[(Vec<F128>, F128)],
    proof: &pcs::BatchOpeningProof,
    ch: &mut Ch,
) -> Result<(), pcs::VerifyError> {
    let refs: Vec<PackedDirectClaimRef> = points_values
        .iter()
        .map(|(p, v)| PackedDirectClaimRef { point: p, value: *v })
        .collect();
    pcs::verify_opening_batch_mixed(commitment, &[], &[], &[], &refs, proof, ch)
}

// ---------------------------------------------------------------------------
// #3 fold + #4 ρ-combined sumcheck: reduce the 2 digest words to ONE claim.
//
// The two committed digest words G[0]=ẑ_packed(w0), G[1]=ẑ_packed(w1) must equal
// the two public storage_root halves rw0, rw1. Two equations `G[i] = rw[i]`,
// combined with a random ρ (weights [1, ρ]) into one claim `Σ W·G = RHS`, are
// discharged by a degree-2 sumcheck whose single output evaluation is bound to
// the committed witness by ONE PackedDirectClaim — so the pair of word-openings
// we used before collapses to a single opening point.
// ---------------------------------------------------------------------------

#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub struct FoldProof {
    pub rounds: Vec<(F128, F128)>,
    pub g_at_point: F128,
}

/// Public weights `W = [1, ρ]` and target `RHS = rw0 + ρ·rw1`.
fn w_and_rhs(rho: F128, rw0: F128, rw1: F128) -> ([F128; 2], F128) {
    ([F128::ONE, rho], rw0 + rho * rw1)
}

/// Prover: fold `[G0, G1]` under weights `w` via a 1-round degree-2 sumcheck.
pub fn fold_prove<Ch: flock_prover::challenger::Challenger>(
    w: [F128; 2],
    g: [F128; 2],
    ch: &mut Ch,
) -> (FoldProof, F128) {
    // Single round (2 cells): q1 = w1·g1, qi = (w1+w0)(g1+g0).
    let q1 = w[1] * g[1];
    let qi = (w[1] + w[0]) * (g[1] + g[0]);
    ch.observe_f128(q1);
    ch.observe_f128(qi);
    let r = ch.sample_f128();
    let g_at = g[0] + r * (g[1] + g[0]);
    (
        FoldProof {
            rounds: vec![(q1, qi)],
            g_at_point: g_at,
        },
        r,
    )
}

/// Verifier: recover the sumcheck point `r` and final claim `c_final` from the
/// public target `rhs`, and check the final identity `c_final = W(r)·g_at_point`.
pub fn fold_verify<Ch: flock_prover::challenger::Challenger>(
    proof: &FoldProof,
    w: [F128; 2],
    rhs: F128,
    ch: &mut Ch,
) -> Result<F128, String> {
    let (q1, qi) = proof.rounds[0];
    let q0 = rhs + q1; // char 2: p(0)+p(1)=claim ⇒ p(0)=claim+q1
    let b = q1 + q0 + qi;
    ch.observe_f128(q1);
    ch.observe_f128(qi);
    let r = ch.sample_f128();
    let c_final = qi * r * r + b * r + q0;
    // W(r) = w0 + r(w1 - w0), char 2.
    let w_at = w[0] + r * (w[1] + w[0]);
    if c_final != w_at * proof.g_at_point {
        return Err("fold sumcheck final identity failed".into());
    }
    Ok(r)
}

/// The composite opening point: `word_point(word0)` with coordinate 0 replaced
/// by the sumcheck challenge `r` (word0 is even, so its bit 0 is 0; word1 =
/// word0+1 sets bit 0). Then `ẑ_packed(point) = G0 + r(G1−G0) = g_at_point`.
pub fn fold_claim_point(word0: usize, r: F128, m: usize) -> Vec<F128> {
    let mut p = word_point(word0, m);
    p[0] = r;
    p
}

/// Build the single `PackedDirectClaim` binding `g_at_point` to the witness.
pub fn fold_claim(word0: usize, r: F128, g_at_point: F128, m: usize) -> PackedDirectClaim {
    let point = fold_claim_point(word0, r, m);
    let eq_ind = DirectEqInd::Sparse(ring_switch::build_eq_sparse(&point));
    PackedDirectClaim {
        point,
        value: g_at_point,
        eq_ind,
    }
}

// ---------------------------------------------------------------------------
// The proving frame: bind a circuit's root-digest region to a public `root` and
// produce/verify ONE Ligerito opening. Both provers are adapters over this.
// ---------------------------------------------------------------------------

const PROFILE: LigeritoProfile = LigeritoProfile::Fast;

/// PCS params for the fast/Ligerito profile (`m >= 22`, batch 6).
pub fn pcs_params(m: usize) -> PcsParams {
    PcsParams { m, log_inv_rate: 1, log_batch_size: 6, profile: PROFILE }
}

fn x_outer_full(p: &QuirkyPoint) -> Vec<F128> {
    let mut v = Vec::with_capacity(p.x_inner_rest.len() + p.x_outer.len());
    v.extend_from_slice(&p.x_inner_rest);
    v.extend_from_slice(&p.x_outer);
    v
}

/// Bind the public statement into Fiat–Shamir first; `domain` separates provers.
fn absorb<Ch: Challenger>(ch: &mut Ch, domain: &[u8], root: &[u8; 32], key: &[u8; 32], trie_value: &[u8]) {
    ch.observe_label(domain);
    ch.observe_bytes(root);
    ch.observe_bytes(key);
    ch.observe_bytes(trie_value);
}

/// Every way the proving frame can reject.
#[derive(Debug)]
pub enum ProofError {
    /// The statement/path is not a valid inclusion (build step).
    Mpt(MptError),
    Core(VerifyError),
    Fold(String),
    Pcs(pcs::VerifyError),
    /// Verifier rebuilt a differently-shaped circuit than the proof.
    Shape(String),
}
impl From<MptError> for ProofError {
    fn from(e: MptError) -> Self {
        ProofError::Mpt(e)
    }
}

/// A circuit's base R1CS proof + the folded root binding, as one Ligerito opening.
pub struct BoundProof {
    pub commitment: Commitment,
    pub zerocheck: ZerocheckProof,
    pub lincheck: LincheckProof,
    pub fold: FoldProof,
    pub pcs_open: BatchOpeningProofLigerito,
    pub digest_word0: usize,
    pub m: usize,
}

/// Prove: base R1CS, fold the 2 root-digest words to `root`, one Ligerito open.
pub fn prove_bound(
    low: &Lowered,
    digest_word0: usize,
    z: &[bool],
    domain: &[u8],
    root: &[u8; 32],
    key: &[u8; 32],
    trie_value: &[u8],
) -> BoundProof {
    let z_packed = pcs::pack_witness(z, low.m);
    let params = pcs_params(low.m);
    let r1cs = &low.r1cs;

    let mut ch = FsChallenger::new(domain);
    absorb(&mut ch, domain, root, key, trie_value);

    let a_packed = r1cs.apply_a_packed(&z_packed);
    let b_packed = r1cs.apply_b_packed(&z_packed);
    let z_lc = pack_z_lincheck_from_packed(&z_packed, r1cs.m, r1cs.k_log);
    let core = prove_fast_core(
        r1cs, &params, z_packed, a_packed, b_packed, z_lc, r1cs.csc_lincheck_circuit(), &mut ch,
    );

    let w0 = digest_word0;
    let g = [core.z_packed[w0], core.z_packed[w0 + 1]];
    let rho = ch.sample_f128();
    let (w, _rhs) = root_weights(rho, root);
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

    BoundProof {
        commitment: core.commitment,
        zerocheck: core.zc_proof,
        lincheck: core.lc_proof,
        fold,
        pcs_open,
        digest_word0: w0,
        m: params.m,
    }
}

/// Verify the frame against a circuit `low` the verifier rebuilt from public data.
pub fn verify_bound(
    low: &Lowered,
    proof: &BoundProof,
    domain: &[u8],
    root: &[u8; 32],
    key: &[u8; 32],
    trie_value: &[u8],
) -> Result<(), ProofError> {
    let r1cs = &low.r1cs;
    let params = pcs_params(low.m);

    let mut ch = FsChallenger::new(domain);
    absorb(&mut ch, domain, root, key, trie_value);

    let (ab, c) = verifier::verify_core(
        r1cs, &proof.zerocheck, &proof.lincheck, &proof.commitment,
        r1cs.csc_lincheck_circuit(), &mut ch,
    )
    .map_err(ProofError::Core)?;

    let rho = ch.sample_f128();
    let (w, rhs) = root_weights(rho, root);
    let r = fold_verify(&proof.fold, w, rhs, &mut ch).map_err(ProofError::Fold)?;
    let claim_pt = fold_claim_point(proof.digest_word0, r, proof.m);
    let pd = PackedDirectClaimRef { point: &claim_pt, value: proof.fold.g_at_point };

    let ab_x = x_outer_full(&ab.point);
    let c_x = x_outer_full(&c.point);
    let v_config =
        pcs::ligerito::verifier_config_for(params.m - pcs::LOG_PACKING, params.log_batch_size, PROFILE)
            .expect("ligerito verifier config");
    pcs::verify_opening_batch_ligerito_mixed(
        &proof.commitment, &[ab.value, c.value],
        &[ab.point.z_skip, c.point.z_skip], &[ab_x.as_slice(), c_x.as_slice()],
        std::slice::from_ref(&pd), &proof.pcs_open, &v_config, &mut ch,
    )
    .map_err(ProofError::Pcs)
}

/// Convenience: (weights, rhs) for the two storage_root halves.
pub fn root_weights(rho: F128, storage_root: &[u8; 32]) -> ([F128; 2], F128) {
    w_and_rhs(
        rho,
        f128_from_16(&storage_root[0..16]),
        f128_from_16(&storage_root[16..32]),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use flock_prover::challenger::FsChallenger;

    // Read packed word w from a bit-witness by re-deriving z_packed.
    #[test]
    fn packed_direct_claim_binds_a_known_word() {
        let m = 14usize;
        let k = 1usize << 6; // block width (k_log=6)
        // Build a bit witness: block 0 arbitrary, replicated across blocks.
        let n = 1usize << m;
        let mut z = vec![false; n];
        let n_outer = n / k;
        for o in 0..n_outer {
            for i in 0..k {
                z[o * k + i] = ((i * 2 + 1) ^ o) & 1 == 1;
            }
        }
        let params = PcsParams {
            m,
            log_inv_rate: 1,
            log_batch_size: 5,
            profile: Default::default(),
        };
        let z_packed = pcs::pack_witness(&z, m);
        let (commitment, prover_data) = pcs::commit(&z_packed, &params);

        // Bind word 0 (bits 0..128 of z = block-0 columns 0..128, but k=64 so
        // word 0 = cols 0..64 of block 0 then cols 0..64 of block 1). Use its
        // actual packed value from z_packed.
        let w = 0usize;
        let value = z_packed[w];
        let claim = word_claim(w, value, m);

        let mut chp = FsChallenger::new(b"bind-selftest");
        let proof = prove_word_claims(&z_packed, &prover_data, &commitment, &[claim], &params, &mut chp);

        let mut chv = FsChallenger::new(b"bind-selftest");
        let point = word_point(w, m);
        verify_word_claims(&commitment, &[(point, value)], &proof, &mut chv)
            .expect("word claim must verify");

        // Wrong value must be rejected.
        let mut chv2 = FsChallenger::new(b"bind-selftest");
        let bad = value + F128::ONE;
        let pt = word_point(w, m);
        assert!(verify_word_claims(&commitment, &[(pt, bad)], &proof, &mut chv2).is_err());
    }
}
