//! Flock-backed Ethereum proof verification.
//!
//! This is the M3 bridge: verify an Ethereum **state** (account) or **storage**
//! proof while *proving the Keccak work through Flock*. For a given proof we
//!
//!   1. verify the Merkle–Patricia structure natively (link every node by its
//!      `keccak256`, recover the value) — see [`crate::mpt`]; and
//!   2. build the full Keccak-256 sponge for every node on the path plus the key
//!      derivation hash, and **prove + verify** every underlying Keccak-f[1600]
//!      permutation with Flock.
//!
//! So the soundness-critical, expensive, post-quantum-relevant part — the hashing
//! — is carried by a verified Flock proof, over the *actual* node bytes of the
//! proof. (The linear sponge/RLP/branch wiring is still checked natively here;
//! moving that wiring in-circuit as Flock glue `G` is the next milestone.)

use flock_prover::challenger::FsChallenger;
use flock_prover::r1cs_hashes::keccak::{KeccakSetup, STATE_BITS, State, lanes_to_state};

use crate::account::{Account, verify_account, verify_storage};
use crate::error::{MptError, Result};
use crate::sponge::keccak256_trace;

/// Outcome of a Flock-backed verification: the recovered value, and how many
/// Keccak-f permutations the Flock proof attested.
#[derive(Debug, Clone)]
pub struct FlockVerified<T> {
    pub value: T,
    pub keccak_perms_proved: usize,
}

/// Verify an account (state) proof, with Flock proving the path's Keccak work.
pub fn flock_verify_account(
    state_root: [u8; 32],
    address: &[u8; 20],
    proof: &[Vec<u8>],
) -> Result<FlockVerified<Option<Account>>> {
    let value = verify_account(state_root, address, proof)?;
    let mut messages: Vec<&[u8]> = vec![address.as_slice()];
    messages.extend(proof.iter().map(|n| n.as_slice()));
    let keccak_perms_proved = prove_keccak_for(&messages)?;
    Ok(FlockVerified {
        value,
        keccak_perms_proved,
    })
}

/// Verify a storage proof, with Flock proving the path's Keccak work.
pub fn flock_verify_storage(
    storage_root: [u8; 32],
    slot: &[u8; 32],
    proof: &[Vec<u8>],
) -> Result<FlockVerified<Option<[u8; 32]>>> {
    let value = verify_storage(storage_root, slot, proof)?;
    let mut messages: Vec<&[u8]> = vec![slot.as_slice()];
    messages.extend(proof.iter().map(|n| n.as_slice()));
    let keccak_perms_proved = prove_keccak_for(&messages)?;
    Ok(FlockVerified {
        value,
        keccak_perms_proved,
    })
}

/// Build the Keccak-f permutation batch for `messages`, prove it with Flock, and
/// verify the proof. Returns the number of *real* (non-padding) permutations.
fn prove_keccak_for(messages: &[&[u8]]) -> Result<usize> {
    // Every Keccak-f permutation across every message's sponge becomes one
    // batched instance. The captured `input` lanes are exactly the states whose
    // permutation Flock will attest.
    let mut inputs: Vec<State> = Vec::new();
    for msg in messages {
        let (_digest, perms) = keccak256_trace(msg);
        for perm in perms {
            inputs.push(lanes_to_state(&perm.input));
        }
    }
    let real = inputs.len();
    assert!(real > 0, "at least one permutation expected");

    // Pad up to the batch size Flock requires (power of two ≥ 8).
    let setup = KeccakSetup::new(real.max(8).next_power_of_two());
    inputs.resize(setup.n_keccaks, [false; STATE_BITS]);

    let mut prover_ch = FsChallenger::new(b"flock-eth-proofs/mpt");
    let (proof, commitment, _claim) = setup.prove_fast_basefold(&inputs, &mut prover_ch);

    let mut verifier_ch = FsChallenger::new(b"flock-eth-proofs/mpt");
    setup
        .verify_basefold(&commitment, &proof, &mut verifier_ch)
        .map_err(|e| MptError::FlockVerify(format!("{e:?}")))?;

    Ok(real)
}
