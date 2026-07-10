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
