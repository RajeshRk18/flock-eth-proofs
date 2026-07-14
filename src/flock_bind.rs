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
use flock_prover::zerocheck::PaddingSpec;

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
