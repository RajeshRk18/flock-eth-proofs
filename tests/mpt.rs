//! End-to-end MPT verification tests.
//!
//! We use the `eth_trie` crate as a *trusted oracle*: it builds the trie and
//! emits real `get_proof` node lists; our verifier (the future Flock spec) must
//! independently accept them and recover the right value. We also cross-check
//! against `eth_trie`'s own `verify_proof` so any disagreement is caught.

use std::sync::Arc;

use eth_trie::{EthTrie, MemoryDB, Trie};

use flock_eth_proofs::account::verify_account;
use flock_eth_proofs::keccak256;
use flock_eth_proofs::mpt::verify_proof;

fn new_trie() -> EthTrie<MemoryDB> {
    EthTrie::new(Arc::new(MemoryDB::new(true)))
}

#[test]
fn single_key_inclusion() {
    let mut trie = new_trie();
    trie.insert(b"flock", b"rocks").unwrap();
    let root = trie.root_hash().unwrap();
    let proof = trie.get_proof(b"flock").unwrap();

    let got = verify_proof(root.0, b"flock", &proof).unwrap();
    assert_eq!(got.as_deref(), Some(&b"rocks"[..]));
}

#[test]
fn shared_prefixes_exercise_branch_and_extension() {
    // Keys with shared prefixes force extension + branch + leaf node types.
    let entries: &[(&[u8], &[u8])] = &[
        (b"do", b"verb"),
        (b"dog", b"puppy"),
        (b"doge", b"coin"),
        (b"horse", b"stallion"),
    ];
    let mut trie = new_trie();
    for (k, v) in entries {
        trie.insert(k, v).unwrap();
    }
    let root = trie.root_hash().unwrap();

    for (k, v) in entries {
        let proof = trie.get_proof(k).unwrap();
        // Our verifier accepts the proof and recovers the value...
        let got = verify_proof(root.0, k, &proof).unwrap();
        assert_eq!(got.as_deref(), Some(*v), "ours disagrees for {k:?}");
        // ...and agrees with eth_trie's own verifier.
        let oracle = trie.verify_proof(root, k, proof).unwrap();
        assert_eq!(oracle.as_deref(), Some(*v), "oracle disagrees for {k:?}");
    }
}

#[test]
fn exclusion_proof_returns_none() {
    let mut trie = new_trie();
    trie.insert(b"dog", b"puppy").unwrap();
    trie.insert(b"horse", b"stallion").unwrap();
    let root = trie.root_hash().unwrap();

    // A key that is absent: eth_trie still returns the nodes proving absence.
    let proof = trie.get_proof(b"cat").unwrap();
    let got = verify_proof(root.0, b"cat", &proof).unwrap();
    assert_eq!(got, None);
}

#[test]
fn tampered_root_is_rejected() {
    let mut trie = new_trie();
    trie.insert(b"flock", b"rocks").unwrap();
    let _ = trie.root_hash().unwrap();
    let proof = trie.get_proof(b"flock").unwrap();

    // Flip the root: no proof node hashes to it ⇒ verification must fail.
    let mut bad_root = trie.root_hash().unwrap().0;
    bad_root[0] ^= 0x01;
    assert!(verify_proof(bad_root, b"flock", &proof).is_err());
}

#[test]
fn realistic_account_proof() {
    // Two accounts keyed by keccak256(address); value = rlp(account).
    let sroot = [0xaau8; 32];
    let chash = [0xbbu8; 32];
    // rlp([nonce=1, balance=256, sroot, chash]) -> long list 0xf8 70 ...
    let mut acct_rlp = vec![0xf8, 70, 0x01, 0x82, 0x01, 0x00, 0xa0];
    acct_rlp.extend_from_slice(&sroot);
    acct_rlp.push(0xa0);
    acct_rlp.extend_from_slice(&chash);

    let address = [0x42u8; 20];
    let address2 = [0x43u8; 20];

    let mut trie = new_trie();
    trie.insert(&keccak256(&address), &acct_rlp).unwrap();
    trie.insert(&keccak256(&address2), &acct_rlp).unwrap();
    let root = trie.root_hash().unwrap();

    let proof = trie.get_proof(&keccak256(&address)).unwrap();
    let acct = verify_account(root.0, &address, &proof).unwrap().unwrap();

    assert_eq!(acct.nonce, 1);
    assert_eq!(acct.balance, 256);
    assert_eq!(acct.storage_root, sroot);
    assert_eq!(acct.code_hash, chash);
}

#[test]
fn empty_keccak_known_answer() {
    // Sanity-anchor the hash: keccak256("") is a well-known constant.
    let h = keccak256(b"");
    let expected =
        hex::decode("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470").unwrap();
    assert_eq!(h.to_vec(), expected);
}
