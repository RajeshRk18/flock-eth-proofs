//! M3 — Flock verifies a REAL mainnet Ethereum state + storage proof.
//!
//! For the WETH fixture this verifies the account (state) proof and the storage
//! proof, with every Keccak-f permutation on each path proven and verified by
//! Flock. Skips gracefully if the fixture is absent.

use std::fs;
use std::path::Path;

use serde::Deserialize;

use flock_eth_proofs::flock_mpt::{flock_verify_account, flock_verify_storage};
use flock_eth_proofs::proof::{EthGetProof, unhex, unhex32};

#[derive(Deserialize)]
struct Fixture {
    #[serde(rename = "stateRoot")]
    state_root: String,
    #[serde(flatten)]
    proof: EthGetProof,
}

fn word32(s: &str) -> [u8; 32] {
    let v = unhex(s).unwrap();
    let mut out = [0u8; 32];
    out[32 - v.len()..].copy_from_slice(&v);
    out
}

#[test]
fn flock_verifies_mainnet_weth_state_and_storage() {
    let path = "fixtures/weth_mainnet.json";
    if !Path::new(path).exists() {
        eprintln!("skipping: {path} not present (run scripts/fetch_fixture.py)");
        return;
    }
    let f: Fixture = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    let state_root = unhex32(&f.state_root).unwrap();
    let address = f.proof.address_bytes().unwrap();
    let acct_proof = f.proof.account_proof_bytes().unwrap();

    // ---- STATE proof, Flock-verified ----
    let r = flock_verify_account(state_root, &address, &acct_proof).unwrap();
    let acct = r.value.expect("account should be present");
    assert_eq!(
        acct.storage_root,
        unhex32(&f.proof.storage_hash).unwrap(),
        "storageHash"
    );
    eprintln!(
        "flock-verified WETH account ({} nodes, {} keccak-f perms proved)",
        acct_proof.len(),
        r.keccak_perms_proved
    );

    // ---- STORAGE proof(s), Flock-verified against the verified storage root ----
    for sp in &f.proof.storage_proof {
        let slot = word32(&sp.key);
        let nodes: Vec<Vec<u8>> = sp.proof.iter().map(|s| unhex(s).unwrap()).collect();
        let r = flock_verify_storage(acct.storage_root, &slot, &nodes).unwrap();
        let expected = word32(&sp.value);
        if expected == [0u8; 32] {
            assert!(r.value.is_none() || r.value == Some([0u8; 32]), "zero slot {}", sp.key);
        } else {
            assert_eq!(r.value, Some(expected), "storage slot {}", sp.key);
        }
        eprintln!(
            "flock-verified storage slot {} ({} nodes, {} keccak-f perms proved)",
            sp.key,
            nodes.len(),
            r.keccak_perms_proved
        );
    }
}
