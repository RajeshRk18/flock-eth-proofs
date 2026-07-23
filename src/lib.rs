//! # flock-eth-proofs
//!
//! See **`ARCHITECTURE.md`** for the full circuit stack, usage, and the design
//! decisions taken building on Flock; `cargo run --release --example end_to_end`
//! proves one storage slot through both prover paths.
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
//! * **M1 ✅:** a correct, well-tested *native* verifier for account and storage
//!   proofs ([`mpt`], [`account`]) — the spec.
//! * **M2 ✅:** the full MPT-inclusion statement in-circuit — `keccak256(rlp(node))`
//!   as the Flock `F` circuit ([`keccak_circuit`]), the parent→child links,
//!   nibble routing, and leaf reconstruction as sound glue ([`storage_circuit`]),
//!   bound to the public root in a single Ligerito opening ([`flock_bind`],
//!   [`flock_storage`]). Storage **and** account proofs; inclusion only.
//! * **M3:** batch many proofs; benchmark vs the paper. ([`flock_mpt`] is an
//!   earlier variant that verifies the MPT natively and proves only the path's
//!   Keccak-f permutations through Flock.)
//!
//! ## Layout
//!
//! * [`rlp`]      — minimal hand-rolled RLP decoder + encoder.
//! * [`nibbles`]  — hex-prefix (compact) path encode/decode.
//! * [`mpt`]      — the generic hexary MPT proof walk (inclusion + exclusion).
//! * [`account`]  — Ethereum account / storage decoding + encoding.
//! * [`proof`]    — `eth_getProof` JSON model for loading real RPC responses.
//! * [`circuit`] / [`keccak_circuit`] — the only-ANDs boolean builder + Keccak.
//! * [`storage_circuit`] — the in-circuit MPT-inclusion statement (sound glue).
//! * [`rlp_circuit`] — in-circuit RLP scan (columnar, no RLC) for private bytes.
//! * [`flock_bind`] / [`flock_storage`] — public binding + native-RLP prove/verify.
//! * [`flock_rlp`] — in-circuit-RLP prove/verify with the node bytes private.

pub mod account;
pub mod circuit;
pub mod error;
pub mod flock_bind;
pub mod flock_rlp;
pub mod flock_storage;
pub mod flock_mpt;
pub mod keccak_circuit;
pub mod mpt;
pub mod nibbles;
pub mod proof;
pub mod rlp;
pub mod rlp_circuit;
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
