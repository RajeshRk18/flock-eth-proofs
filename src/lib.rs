//! # flock-eth-proofs
//!
//! Native Ethereum **Merkle–Patricia Trie (MPT)** state / storage proof
//! verification — the reference *specification* that will later be compiled into
//! [Flock](https://github.com/succinctlabs/flock) batch-hash circuits.
//!
//! ## Why this exists
//!
//! Flock proves *batches of one fixed Boolean circuit* `F` (a standard hash —
//! SHA-256, Keccak-f[1600], BLAKE3) tied together by a *simple linear glue*
//! circuit `G` (today: hash-chains and Merkle paths). Ethereum state proofs are
//! a near-ideal target: verifying an `eth_getProof` response is *dominated by
//! Keccak-256 calls* (`keccak256(rlp(node)) == hash-referenced-by-parent`),
//! wired by the parent→child hash links — i.e. exactly Flock's Merkle glue.
//!
//! ## Roadmap (this crate)
//!
//! * **M1 (here):** a correct, well-tested *native* verifier for account and
//!   storage proofs. This is the spec.
//! * **M2:** express one MPT node check (`keccak256(rlp(node))`) as the Flock
//!   `F` circuit, and the parent→child link as `G`; prove a single path.
//! * **M3:** batch many node checks / many proofs; benchmark vs the paper.
//!
//! ## Layout
//!
//! * [`rlp`]      — minimal, hand-rolled RLP decoder (the byte-level rules we
//!                  must eventually reproduce in-circuit).
//! * [`nibbles`]  — hex-prefix (compact) path encoding.
//! * [`mpt`]      — the generic hexary MPT proof walk (inclusion + exclusion).
//! * [`account`]  — Ethereum account / storage decoding on top of [`mpt`].
//! * [`proof`]    — `eth_getProof` JSON model for loading real RPC responses.

pub mod account;
pub mod circuit;
pub mod error;
pub mod flock_bind;
pub mod flock_storage;
pub mod flock_mpt;
pub mod keccak_circuit;
pub mod mpt;
pub mod nibbles;
pub mod proof;
pub mod rlp;
pub mod sponge;
pub mod storage_circuit;

pub use error::{MptError, Result};

/// Ethereum's **Keccak-256** (the original Keccak padding, *not* NIST SHA3-256).
///
/// This is the single hash that every MPT link is built from, and the `F`
/// circuit a Flock proof of this verifier would batch.
pub fn keccak256(data: &[u8]) -> [u8; 32] {
    use tiny_keccak::{Hasher, Keccak};
    let mut k = Keccak::v256();
    let mut out = [0u8; 32];
    k.update(data);
    k.finalize(&mut out);
    out
}

/// Root of the empty trie = `keccak256(rlp("")) = keccak256(0x80)`.
///
/// Computed rather than hardcoded so there is no chance of a transcription bug
/// (it should equal the well-known `0x56e81f17…b421`).
pub fn empty_trie_root() -> [u8; 32] {
    keccak256(&[0x80])
}
