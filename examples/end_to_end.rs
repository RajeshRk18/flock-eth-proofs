//! End-to-end demonstration of the whole crate: build a real storage trie, then
//! prove one slot's value through Flock **both ways** —
//!   1. native-RLP  (`flock_storage`, public bytes, cheapest), and
//!   2. in-circuit-RLP (`flock_rlp`, node bytes private, sizes hidden).
//!
//! Run: `cargo run --release --example end_to_end`
//!
//! See ARCHITECTURE.md for how each layer works and why.

use std::sync::Arc;

use eth_trie::{EthTrie, MemoryDB, Trie};

use flock_eth_proofs::flock_rlp::{prove_storage_rlp, verify_storage_rlp};
use flock_eth_proofs::flock_storage::{prove_storage, verify_storage};
use flock_eth_proofs::keccak256;
use flock_eth_proofs::rlp;

fn main() {
    // --- Build a storage trie with many entries, pick the deepest slot whose
    //     path is entirely branch nodes (what the in-circuit-RLP v1 handles). ---
    let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
    let mut entries = Vec::new();
    for s in 0u32..600 {
        let mut slot = [0u8; 32];
        slot[28..32].copy_from_slice(&s.to_be_bytes());
        let value = [(s as u8) | 1; 32]; // non-zero 32-byte value
        trie.insert(&keccak256(&slot), &rlp::encode_bytes(&value)).unwrap();
        entries.push((slot, value));
    }
    let storage_root = trie.root_hash().unwrap().0;

    let all_branch = |p: &[Vec<u8>]| {
        p[..p.len() - 1]
            .iter()
            .all(|n| rlp::decode(n).unwrap().into_list().unwrap().len() == 17)
    };
    let (mut best, mut slot, mut value) = (Vec::new(), [0u8; 32], [0u8; 32]);
    for (s, v) in &entries {
        let p = trie.get_proof(&keccak256(s)).unwrap();
        if p.len() > best.len() && all_branch(&p) {
            best = p;
            slot = *s;
            value = *v;
        }
    }
    let full: Vec<&[u8]> = best.iter().map(|v| v.as_slice()).collect();
    let hashed = &full[..full.len() - 1]; // branch nodes; the leaf is separate

    println!("storage_root = 0x{}", hex::encode(storage_root));
    println!("slot         = 0x{}", hex::encode(slot));
    println!("value        = 0x{}", hex::encode(value));
    println!("proof path   = {} nodes ({} branches + leaf)\n", full.len(), hashed.len());

    // --- 1. Native-RLP: RLP/routing native over public, hash-authenticated nodes.
    let t = std::time::Instant::now();
    let p1 = prove_storage(&storage_root, &slot, &value, &full).expect("prove");
    verify_storage(&p1, &storage_root, &slot, &value).expect("verify");
    // Soundness: a wrong value must be rejected.
    let mut bad = value;
    bad[31] ^= 1;
    assert!(verify_storage(&p1, &storage_root, &slot, &bad).is_err());
    println!("[1] native-RLP   : proved + verified (wrong value rejected)  [{:?}]", t.elapsed());

    // --- 2. In-circuit-RLP: node bytes PRIVATE, routing scanned in-circuit,
    //        byte-lengths hidden in a fixed buffer. Verifier never sees the bytes.
    let t = std::time::Instant::now();
    let p2 = prove_storage_rlp(&storage_root, &slot, &value, hashed).expect("prove");
    verify_storage_rlp(&p2, &storage_root, &slot, &value).expect("verify");
    let mut bad = value;
    bad[0] ^= 1;
    assert!(verify_storage_rlp(&p2, &storage_root, &slot, &bad).is_err());
    println!("[2] in-circuit-RLP: proved + verified (bytes private, sizes hidden)  [{:?}]", t.elapsed());

    println!("\nBoth proofs attest: storage_root maps keccak256(slot) -> rlp(value),");
    println!("with all Keccak + MPT linking enforced in-circuit through Flock.");
}
