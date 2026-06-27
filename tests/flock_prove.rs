//! M2 — first real integration with Flock as a dependency.
//!
//! This proves (and verifies) a *batch of Keccak-f[1600] permutations* with
//! Flock, where the input states are seeded from the bytes of a real MPT proof
//! path. Keccak-256 of each node is the dominant cost of MPT verification, so
//! this exercises the `F` (batched-hash) half of the eventual Ethereum-state
//! statement end-to-end through `flock-prover`.
//!
//! What is NOT yet here (tracked as M3): the Keccak *sponge* around the
//! permutation (pad/absorb/squeeze) and the linear glue `G` that links each
//! node's hash to the slot in its parent (RLP framing + 17-ary branch routing).

use std::sync::Arc;

use eth_trie::{EthTrie, MemoryDB, Trie};

use flock_prover::challenger::FsChallenger;
use flock_prover::r1cs_hashes::keccak::{KeccakSetup, STATE_BITS, State};

/// Pack the first 1600 bits (200 bytes, little-endian within each byte) of a
/// node into a Keccak state. (Sponge absorb/pad is M3; here we just need
/// well-defined inputs to prove the permutation over.)
fn node_to_state(node: &[u8]) -> State {
    let mut s = [false; STATE_BITS];
    let bytes = node.len().min(STATE_BITS / 8);
    for byte in 0..bytes {
        for bit in 0..8 {
            if (node[byte] >> bit) & 1 == 1 {
                s[byte * 8 + bit] = true;
            }
        }
    }
    s
}

#[test]
fn flock_proves_keccak_batch_over_mpt_nodes() {
    // A real MPT proof path (deep enough to span several node types).
    let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
    for i in 0..64u16 {
        trie.insert(&i.to_be_bytes(), &[i as u8; 48]).unwrap();
    }
    let _ = trie.root_hash().unwrap();
    let nodes = trie.get_proof(&0u16.to_be_bytes()).unwrap();
    assert!(!nodes.is_empty(), "expected a non-empty proof path");

    // Build the batch: one Keccak state per node, padded up to the batch size.
    let setup = KeccakSetup::new(8);
    let n = setup.n_keccaks;
    let mut states: Vec<State> = nodes.iter().take(n).map(|nd| node_to_state(nd)).collect();
    while states.len() < n {
        states.push([false; STATE_BITS]);
    }

    // Prove the batch, then verify it — the full commit→zerocheck→lincheck→open
    // pipeline, driven from this crate. We use the BaseFold backend because the
    // Ligerito (production) backend requires m ≥ ~21, i.e. larger batches; the
    // entry point is the same `prove_fast` once the batch is big enough.
    let mut ch = FsChallenger::new(b"flock-eth-proofs/m2");
    let (proof, commitment, _claim) = setup.prove_fast_basefold(&states, &mut ch);

    let mut chv = FsChallenger::new(b"flock-eth-proofs/m2");
    setup
        .verify_basefold(&commitment, &proof, &mut chv)
        .expect("flock keccak-batch proof must verify");
}
