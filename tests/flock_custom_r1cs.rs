//! Foundation gate for the in-circuit MPT statement: can we build an ARBITRARY
//! boolean R1CS and prove+verify it through flock's GENERIC prover (not the
//! keccak-specific KeccakSetup)? Everything in the no-compromise plan (keccak-f
//! as constraints → sponge → MPT linking → public binding) stands on this.
//!
//! The toy circuit: base block where rows 0..g of a_0/b_0 are empty and the
//! rest identity. With C = I, an empty row r forces `(A·z)_r·(B·z)_r = 0·0 = 0`
//! and `(C·z)_r = z_r`, i.e. it pins committed wire r to 0. Other rows are the
//! tautology `z_i·z_i = z_i` (true for bits over GF(2)).

use flock_prover::challenger::FsChallenger;
use flock_prover::pcs::{self, PcsParams};
use flock_prover::prover::prove;
use flock_prover::r1cs::{BlockR1cs, SparseBinaryMatrix};
use flock_prover::verifier::verify;

fn pin_first_g_zero(m: usize, k_log: usize, k_skip: usize, g: usize) -> BlockR1cs {
    let k = 1usize << k_log;
    let gate = SparseBinaryMatrix {
        num_rows: k,
        num_cols: k,
        rows: (0..k)
            .map(|i| if i < g { vec![] } else { vec![i] })
            .collect(),
    };
    let identity = SparseBinaryMatrix {
        num_rows: k,
        num_cols: k,
        rows: (0..k).map(|i| vec![i]).collect(),
    };
    BlockR1cs {
        m,
        k_log,
        k_skip,
        useful_bits: k,
        a_0: gate.clone(),
        b_0: gate,
        c_0: identity,
        const_pin: None,
        digest_cache: std::sync::OnceLock::new(),
        csc_cache: std::sync::OnceLock::new(),
    }
}

#[test]
fn generic_custom_r1cs_proves_and_verifies() {
    let (m, k_log, k_skip, g) = (14usize, 6usize, 6usize, 3usize);
    let r1cs = pin_first_g_zero(m, k_log, k_skip, g);
    let k = 1usize << k_log;

    // Witness: per block, wires [0, g) must be 0; the rest arbitrary bits.
    let mut z = vec![false; r1cs.n()];
    for i_outer in 0..(1usize << (m - k_log)) {
        for i_inner in g..k {
            z[i_inner + i_outer * k] = (i_inner ^ i_outer) & 1 == 1;
        }
    }
    assert!(r1cs.satisfies(&z), "honest witness must satisfy");

    let pcs_params = PcsParams {
        m,
        log_inv_rate: 1,
        log_batch_size: 5,
        profile: Default::default(),
    };

    let mut ch_p = FsChallenger::new(b"flock-eth-proofs/custom-r1cs");
    let z_packed = pcs::pack_witness(&z, m);
    let (proof, commitment, claim_p) = prove(&r1cs, &z_packed, &pcs_params, &mut ch_p);

    let mut ch_v = FsChallenger::new(b"flock-eth-proofs/custom-r1cs");
    let lc = r1cs.sparse_lincheck_circuit();
    let claim_v = verify(&r1cs, &commitment, &proof, &lc, &mut ch_v).expect("verify ok");
    assert_eq!(claim_p, claim_v);
}

#[test]
fn cheating_witness_fails_to_satisfy() {
    // Sanity: a witness that violates the pin is rejected by `satisfies`
    // (the in-circuit guarantee we will rely on for MPT constraints).
    let (m, k_log) = (14usize, 6usize);
    let r1cs = pin_first_g_zero(m, k_log, 6, 3);
    let k = 1usize << k_log;
    let mut z = vec![false; r1cs.n()];
    z[1] = true; // wire 1 must be pinned to 0 → violates
    assert!(!r1cs.satisfies(&z));
}
