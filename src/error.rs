//! Error type for proof verification.

use thiserror::Error;

#[derive(Debug, Error, PartialEq, Eq)]
pub enum MptError {
    #[error("RLP decode error: {0}")]
    Rlp(String),

    /// A node referenced by a parent hash was not present in the proof, so the
    /// path could not be resolved.
    #[error("proof too short: referenced node missing (resolved {0} nibbles)")]
    ProofTooShort(usize),

    /// A node had neither 2 nor 17 items.
    #[error("malformed node: {0} items at nibble depth {1}")]
    BadNode(usize, usize),

    /// The proof exceeded the maximum possible trie depth (cycle / junk).
    #[error("proof exceeded maximum depth")]
    DepthExceeded,

    /// The leaf value did not RLP-decode as a 4-field account.
    #[error("malformed account RLP")]
    BadAccount,

    /// A storage value exceeded 32 bytes.
    #[error("storage value too large")]
    BadStorageValue,

    #[error("hex decode error: {0}")]
    Hex(String),

    /// The Flock proof attesting the path's Keccak-f permutations did not verify.
    #[error("flock proof verification failed: {0}")]
    FlockVerify(String),
}

pub type Result<T> = core::result::Result<T, MptError>;
