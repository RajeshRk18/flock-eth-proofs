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

    /// The path does not prove *inclusion* of the key (an empty branch slot, a
    /// diverging extension/leaf partial path, or a branch-terminated key): the
    /// key is absent, so there is no `key -> value` inclusion statement to prove.
    #[error("path does not prove inclusion at nibble depth {0}")]
    NotIncluded(usize),

    /// A node shape the in-circuit builder does not (yet) handle — e.g. an on-path
    /// child that is inlined but is not a leaf. Rejecting is sound (never accepts a
    /// false proof); it only means this particular proof shape is unsupported.
    #[error("unsupported node shape at nibble depth {0}: {1}")]
    Unsupported(usize, String),

    /// The public `(key, value)` does not match the leaf actually on the path:
    /// the natively reconstructed leaf differs from the proof's leaf. (Prover-side
    /// guard — the statement being proved is false for this proof.)
    #[error("reconstructed leaf does not match the proof leaf")]
    LeafMismatch,
}

pub type Result<T> = core::result::Result<T, MptError>;
