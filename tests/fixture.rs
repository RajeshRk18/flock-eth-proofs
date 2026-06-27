//! Verify a real mainnet `eth_getProof` fixture (run `scripts/fetch_fixture.py`
//! to refresh). Skips gracefully if the fixture is absent (e.g. no network in
//! CI), so this is safe to keep in the default test set.

use std::fs;
use std::path::Path;

use serde::Deserialize;

use flock_eth_proofs::account::{verify_account, verify_storage};
use flock_eth_proofs::proof::{EthGetProof, unhex, unhex32};

#[derive(Deserialize)]
struct Fixture {
    #[serde(rename = "stateRoot")]
    state_root: String,
    #[serde(flatten)]
    proof: EthGetProof,
}

fn quantity_u64(s: &str) -> u64 {
    unhex(s).unwrap().iter().fold(0u64, |a, &b| (a << 8) | b as u64)
}
fn quantity_u128(s: &str) -> u128 {
    unhex(s).unwrap().iter().fold(0u128, |a, &b| (a << 8) | b as u128)
}
fn word32(s: &str) -> [u8; 32] {
    let v = unhex(s).unwrap();
    let mut out = [0u8; 32];
    out[32 - v.len()..].copy_from_slice(&v);
    out
}

#[test]
fn mainnet_weth_account_and_storage() {
    let path = "fixtures/weth_mainnet.json";
    if !Path::new(path).exists() {
        eprintln!("skipping: {path} not present (run scripts/fetch_fixture.py)");
        return;
    }
    let f: Fixture = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    let state_root = unhex32(&f.state_root).unwrap();
    let address = f.proof.address_bytes().unwrap();
    let acct_proof = f.proof.account_proof_bytes().unwrap();

    // Account inclusion against the block's state root.
    let acct = verify_account(state_root, &address, &acct_proof)
        .unwrap()
        .expect("account should be present");

    // Our recovered fields must match what the RPC reported.
    assert_eq!(acct.nonce, quantity_u64(&f.proof.nonce), "nonce");
    assert_eq!(acct.balance, quantity_u128(&f.proof.balance), "balance");
    assert_eq!(acct.code_hash, unhex32(&f.proof.code_hash).unwrap(), "codeHash");
    assert_eq!(
        acct.storage_root,
        unhex32(&f.proof.storage_hash).unwrap(),
        "storageHash"
    );

    // Each storage slot resolves against the (just-verified) storage root.
    for sp in &f.proof.storage_proof {
        let slot = word32(&sp.key);
        let nodes: Vec<Vec<u8>> = sp.proof.iter().map(|s| unhex(s).unwrap()).collect();
        let got = verify_storage(acct.storage_root, &slot, &nodes).unwrap();
        let expected = word32(&sp.value);
        if expected == [0u8; 32] {
            assert!(got.is_none() || got == Some([0u8; 32]), "zero slot {}", sp.key);
        } else {
            assert_eq!(got, Some(expected), "storage slot {}", sp.key);
        }
    }

    eprintln!(
        "verified WETH account ({} nodes) + {} storage slot(s) at {}",
        acct_proof.len(),
        f.proof.storage_proof.len(),
        f.state_root
    );
}
