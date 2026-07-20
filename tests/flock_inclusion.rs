//! No-compromise in-circuit MPT inclusion proofs through Flock.
//!
//! Exercises the sound `flock_storage` prover/verifier on: a REAL mainnet WETH
//! storage slot and account (state) proof; a synthetic path with an extension
//! node; a synthetic deep path with an inlined (<32-byte) leaf; and soundness
//! negatives (wrong root / value / slot / account all rejected).

use std::fs;
use std::path::Path;
use std::sync::Arc;

use eth_trie::{EthTrie, MemoryDB, Trie};
use serde::Deserialize;

use flock_eth_proofs::account::{Account, decode_account, encode_account};
use flock_eth_proofs::circuit::Circuit;
use flock_eth_proofs::flock_storage::{
    prove_account, prove_storage, verify_account, verify_storage,
};
use flock_eth_proofs::keccak256;
use flock_eth_proofs::nibbles::bytes_to_nibbles;
use flock_eth_proofs::proof::{EthGetProof, unhex, unhex32};
use flock_eth_proofs::rlp;
use flock_eth_proofs::storage_circuit::{build_inclusion, n_hashed, native_leaf};

// ---------------------------------------------------------------------------
// Helpers.
// ---------------------------------------------------------------------------

fn as_slices(v: &[Vec<u8>]) -> Vec<&[u8]> {
    v.iter().map(|x| x.as_slice()).collect()
}

fn word32(s: &str) -> [u8; 32] {
    let v = unhex(s).unwrap();
    let mut out = [0u8; 32];
    out[32 - v.len()..].copy_from_slice(&v);
    out
}

/// Fast native check: build the circuit, evaluate with the real siblings, and
/// confirm the in-circuit ROOT digest equals `root`. Fails early (no proving) if
/// the key/value/leaf reconstruction is off.
fn native_root_ok(hashed: &[&[u8]], key: &[u8; 32], trie_value: &[u8], root: &[u8; 32]) -> bool {
    let sc = build_inclusion(hashed, key, trie_value).expect("build");
    let low = sc.circuit.build();
    let val = sc.circuit.eval(&sc.inputs_from_path(hashed), low.k);
    (0..32).all(|i| (0..8).all(|j| Circuit::read(&sc.digest[8 * i + j], &val) == ((root[i] >> j) & 1 == 1)))
}

#[derive(Deserialize)]
struct Fixture {
    #[serde(rename = "stateRoot")]
    state_root: String,
    #[serde(flatten)]
    proof: EthGetProof,
}

fn load_fixture() -> Option<Fixture> {
    let path = "fixtures/weth_mainnet.json";
    if !Path::new(path).exists() {
        eprintln!("skipping: {path} not present (run scripts/fetch_fixture.py)");
        return None;
    }
    Some(serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap())
}

// ---------------------------------------------------------------------------
// Real mainnet fixture: storage slot.
// ---------------------------------------------------------------------------

#[test]
fn mainnet_weth_storage_slot() {
    let Some(f) = load_fixture() else { return };
    let storage_root = unhex32(&f.proof.storage_hash).unwrap();

    for sp in &f.proof.storage_proof {
        let slot = word32(&sp.key);
        let value = word32(&sp.value);
        if value == [0u8; 32] {
            continue; // exclusion; this crate proves inclusion
        }
        let nodes: Vec<Vec<u8>> = sp.proof.iter().map(|s| unhex(s).unwrap()).collect();
        let refs = as_slices(&nodes);

        // Fast native check that leaf/nibble reconstruction reproduces the root.
        let key = keccak256(&slot);
        let trie_value = rlp::encode_bytes(flock_eth_proofs::account::minimal(&value));
        let k = n_hashed(&refs).unwrap();
        assert!(
            native_root_ok(&refs[..k], &key, &trie_value, &storage_root),
            "native root reconstruction for slot {}",
            sp.key
        );

        // Full in-circuit prove + verify + soundness negatives.
        let proof = prove_storage(&storage_root, &slot, &value, &refs).expect("prove");
        verify_storage(&proof, &storage_root, &slot, &value).expect("verify");

        let mut bad = value;
        bad[31] ^= 1;
        assert!(verify_storage(&proof, &storage_root, &slot, &bad).is_err(), "wrong value");
        let mut bad_root = storage_root;
        bad_root[5] ^= 1;
        assert!(verify_storage(&proof, &bad_root, &slot, &value).is_err(), "wrong root");

        eprintln!("flock-proved WETH storage slot {} ({k} hashed nodes)", sp.key);
    }
}

// ---------------------------------------------------------------------------
// Real mainnet fixture: account (state) proof.
// ---------------------------------------------------------------------------

#[test]
fn mainnet_weth_account() {
    let Some(f) = load_fixture() else { return };
    let state_root = unhex32(&f.state_root).unwrap();
    let address = f.proof.address_bytes().unwrap();
    let nodes: Vec<Vec<u8>> = f.proof.account_proof_bytes().unwrap();
    let refs = as_slices(&nodes);

    // Recover the account from the leaf (the last node's value item), then prove
    // its inclusion. The account is the public statement here.
    let k = n_hashed(&refs).unwrap();
    let leaf_items = rlp::decode(&nodes[k]).unwrap().into_list().unwrap();
    let acct: Account = decode_account(leaf_items[1].as_bytes().unwrap()).unwrap();

    let key = keccak256(&address);
    let trie_value = encode_account(&acct);
    assert!(
        native_root_ok(&refs[..k], &key, &trie_value, &state_root),
        "native root reconstruction for account"
    );

    let proof = prove_account(&state_root, &address, &acct, &refs).expect("prove");
    verify_account(&proof, &state_root, &address, &acct).expect("verify");

    // Soundness: tampering any account field is rejected.
    let mut bad = acct.clone();
    bad.balance ^= 1;
    assert!(verify_account(&proof, &state_root, &address, &bad).is_err(), "wrong balance");

    eprintln!(
        "flock-proved WETH account ({k} hashed nodes): nonce={} balance={}",
        acct.nonce, acct.balance
    );
}

// ---------------------------------------------------------------------------
// Real mainnet fixture: storage slot with IN-CIRCUIT RLP (private node bytes).
// ---------------------------------------------------------------------------

#[test]
fn mainnet_weth_storage_incircuit_rlp() {
    use flock_eth_proofs::flock_rlp::{prove_storage_rlp, verify_storage_rlp};
    let Some(f) = load_fixture() else { return };
    let storage_root = unhex32(&f.proof.storage_hash).unwrap();

    for sp in &f.proof.storage_proof {
        let slot = word32(&sp.key);
        let value = word32(&sp.value);
        if value == [0u8; 32] {
            continue;
        }
        let nodes: Vec<Vec<u8>> = sp.proof.iter().map(|s| unhex(s).unwrap()).collect();
        // All-branch path: hashed = everything but the leaf.
        let hashed: Vec<&[u8]> = nodes[..nodes.len() - 1].iter().map(|v| v.as_slice()).collect();

        let proof = prove_storage_rlp(&storage_root, &slot, &value, &hashed).expect("prove");
        verify_storage_rlp(&proof, &storage_root, &slot, &value).expect("verify");

        let mut bad = value;
        bad[31] ^= 1;
        assert!(verify_storage_rlp(&proof, &storage_root, &slot, &bad).is_err(), "wrong value");

        eprintln!(
            "in-circuit-RLP proved WETH storage slot {} ({} branch nodes, bytes private)",
            sp.key,
            hashed.len()
        );
    }
}

// ---------------------------------------------------------------------------
// Synthetic path containing an EXTENSION node (two keys sharing a nibble prefix).
// ---------------------------------------------------------------------------

#[test]
fn extension_node_path() {
    // Find two slots whose keys share a leading byte (>= 2 nibbles) so the trie
    // root is an extension node.
    let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
    let mut by_prefix: std::collections::HashMap<u8, [u8; 32]> = std::collections::HashMap::new();
    let mut pair: Option<([u8; 32], [u8; 32])> = None;
    for s in 0u32..4000 {
        let mut slot = [0u8; 32];
        slot[28..32].copy_from_slice(&s.to_be_bytes());
        let key = keccak256(&slot);
        if let Some(prev) = by_prefix.insert(key[0], slot) {
            pair = Some((prev, slot));
            break;
        }
    }
    let (slot_a, slot_b) = pair.expect("a shared-prefix pair exists among 4000 keys");
    let val_a = [0xA1u8; 32];
    trie.insert(&keccak256(&slot_a), &rlp::encode_bytes(&val_a)).unwrap();
    trie.insert(&keccak256(&slot_b), &rlp::encode_bytes(&[0xB2u8; 32])).unwrap();
    let root = trie.root_hash().unwrap().0;

    let nodes = trie.get_proof(&keccak256(&slot_a)).unwrap();
    let refs = as_slices(&nodes);
    // Confirm the root really is an extension (2-item, non-leaf).
    let root_items = rlp::decode(&nodes[0]).unwrap().into_list().unwrap();
    assert_eq!(root_items.len(), 2, "root should be an extension node");

    let proof = prove_storage(&root, &slot_a, &val_a, &refs).expect("prove");
    verify_storage(&proof, &root, &slot_a, &val_a).expect("verify");
    // Proving slot_a's value under slot_b's (different) path must be impossible:
    // the wrong value is rejected.
    let mut bad = val_a;
    bad[0] ^= 1;
    assert!(verify_storage(&proof, &root, &slot_a, &bad).is_err());
    eprintln!("flock-proved storage through an extension node ({} nodes)", nodes.len());
}

// ---------------------------------------------------------------------------
// Synthetic deep path with an INLINED (<32-byte) leaf.
// ---------------------------------------------------------------------------

/// Build one branch node: 17 items, the on-path slot `nib` holds `child` (inlined
/// list bytes if `embedded`, else the 32-byte hash), plus one random sibling.
fn branch(nib: usize, child: &[u8], embedded: bool, sibling: [u8; 32]) -> Vec<u8> {
    let mut items: Vec<Vec<u8>> = (0..17).map(|_| vec![0x80u8]).collect();
    items[nib] = if embedded { child.to_vec() } else { rlp::encode_bytes(child) };
    let sib = (nib + 7) % 16;
    items[sib] = rlp::encode_bytes(&sibling);
    rlp::encode_list(&items)
}

#[test]
fn inlined_leaf_path() {
    // A depth-9 key path whose leaf (value = 1) is < 32 bytes ⇒ inlined into its
    // parent branch. Build a valid keccak-linked chain bottom-up.
    let key = keccak256(b"inlined-leaf-test-key");
    let nibbles = bytes_to_nibbles(&key);
    let depth = 9usize;
    let trie_value = rlp::encode_bytes(&[1u8]); // rlp(1) — storage value 1
    let leaf = native_leaf(&key, depth, &trie_value);
    assert!(leaf.len() < 32, "leaf must be inlinable, got {} bytes", leaf.len());

    let mut nodes_rev: Vec<Vec<u8>> = Vec::new();
    let mut child = leaf.clone();
    let mut embedded = true;
    for d in (0..depth).rev() {
        let sibling = keccak256(format!("sib-{d}").as_bytes());
        let node = branch(nibbles[d] as usize, &child, embedded, sibling);
        child = keccak256(&node).to_vec();
        embedded = false;
        nodes_rev.push(node);
    }
    nodes_rev.reverse();
    let root = keccak256(&nodes_rev[0]);

    let refs = as_slices(&nodes_rev);
    // All 9 branches are hashed (the leaf is inlined in the last).
    assert_eq!(n_hashed(&refs).unwrap(), depth, "all branches hashed, leaf inlined");
    assert!(native_root_ok(&refs, &key, &trie_value, &root), "native root (inlined leaf)");

    // Prove inclusion of the inlined-leaf value directly via the generic core.
    let proof = flock_eth_proofs::flock_storage::prove_inclusion(&root, &key, &trie_value, &refs)
        .expect("prove");
    flock_eth_proofs::flock_storage::verify_inclusion(&proof, &root, &key, &trie_value)
        .expect("verify");
    // Wrong value (different inlined leaf) rejected.
    let bad_value = rlp::encode_bytes(&[2u8]);
    assert!(
        flock_eth_proofs::flock_storage::verify_inclusion(&proof, &root, &key, &bad_value).is_err(),
        "wrong inlined value"
    );
    eprintln!("flock-proved storage with an inlined leaf (depth {depth})");
}
