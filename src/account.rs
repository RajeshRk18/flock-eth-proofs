//! Ethereum-specific layer over the generic [`crate::mpt`] verifier.
//!
//! The **state trie** maps `keccak256(address)` to the RLP of an account
//! `[nonce, balance, storageRoot, codeHash]`. Each account has its own
//! **storage trie** mapping `keccak256(slot)` to `rlp(value)` (a big-endian
//! word with leading zeros stripped).

use crate::error::{MptError, Result};
use crate::keccak256;
use crate::mpt;
use crate::rlp;

/// A decoded Ethereum account (the value stored in the state trie).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Account {
    pub nonce: u64,
    /// Balance in wei. The total supply (~1.2e26 wei) fits comfortably in u128.
    pub balance: u128,
    pub storage_root: [u8; 32],
    pub code_hash: [u8; 32],
}

/// RLP-encode an account into the exact bytes stored at its state-trie leaf —
/// `rlp([nonce, balance, storageRoot, codeHash])` — the inverse of
/// [`decode_account`]. Integer fields use minimal big-endian encoding.
pub fn encode_account(a: &Account) -> Vec<u8> {
    rlp::encode_list(&[
        rlp::encode_bytes(minimal(&a.nonce.to_be_bytes())),
        rlp::encode_bytes(minimal(&a.balance.to_be_bytes())),
        rlp::encode_bytes(&a.storage_root),
        rlp::encode_bytes(&a.code_hash),
    ])
}

/// Strip leading zero bytes (the canonical minimal big-endian encoding of an
/// integer; an all-zero input becomes the empty string).
pub fn minimal(be: &[u8]) -> &[u8] {
    let start = be.iter().position(|&b| b != 0).unwrap_or(be.len());
    &be[start..]
}

/// Decode the RLP value stored at an account leaf.
pub fn decode_account(blob: &[u8]) -> Result<Account> {
    let list = rlp::decode(blob)?.into_list()?;
    if list.len() != 4 {
        return Err(MptError::BadAccount);
    }
    let nonce = be_to_u64(list[0].as_bytes()?)?;
    let balance = be_to_u128(list[1].as_bytes()?)?;
    let storage_root = fixed32(list[2].as_bytes()?).ok_or(MptError::BadAccount)?;
    let code_hash = fixed32(list[3].as_bytes()?).ok_or(MptError::BadAccount)?;
    Ok(Account {
        nonce,
        balance,
        storage_root,
        code_hash,
    })
}

/// Verify an account proof against a state root.
///
/// Returns `Ok(None)` if the account is provably empty (absent).
pub fn verify_account(
    state_root: [u8; 32],
    address: &[u8; 20],
    proof: &[Vec<u8>],
) -> Result<Option<Account>> {
    let key = keccak256(address);
    match mpt::verify_proof(state_root, &key, proof)? {
        Some(blob) => Ok(Some(decode_account(&blob)?)),
        None => Ok(None),
    }
}

/// Verify a storage proof against an account's storage root.
///
/// Returns the 32-byte value (left-padded), or `Ok(None)` if the slot is zero
/// (provably absent from the storage trie).
pub fn verify_storage(
    storage_root: [u8; 32],
    slot: &[u8; 32],
    proof: &[Vec<u8>],
) -> Result<Option<[u8; 32]>> {
    let key = keccak256(slot);
    match mpt::verify_proof(storage_root, &key, proof)? {
        Some(blob) => {
            // The trie value is itself rlp(word-with-leading-zeros-stripped).
            let word = rlp::decode(&blob)?.as_bytes()?.to_vec();
            if word.len() > 32 {
                return Err(MptError::BadStorageValue);
            }
            let mut out = [0u8; 32];
            out[32 - word.len()..].copy_from_slice(&word);
            Ok(Some(out))
        }
        None => Ok(None),
    }
}

fn be_to_u64(b: &[u8]) -> Result<u64> {
    if b.len() > 8 {
        return Err(MptError::BadAccount);
    }
    Ok(b.iter().fold(0u64, |acc, &x| (acc << 8) | x as u64))
}

fn be_to_u128(b: &[u8]) -> Result<u128> {
    if b.len() > 16 {
        return Err(MptError::BadAccount);
    }
    Ok(b.iter().fold(0u128, |acc, &x| (acc << 8) | x as u128))
}

fn fixed32(b: &[u8]) -> Option<[u8; 32]> {
    if b.len() != 32 {
        return None;
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(b);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decode_empty_account() {
        // account = [ nonce=0, balance=0, storageRoot, codeHash ]
        // 0x80, 0x80, 0xa0+32, 0xa0+32 -> payload len 68 -> long list 0xf8 0x44
        let sroot = [0x11u8; 32];
        let chash = [0x22u8; 32];
        let mut blob = vec![0xf8, 0x44, 0x80, 0x80, 0xa0];
        blob.extend_from_slice(&sroot);
        blob.push(0xa0);
        blob.extend_from_slice(&chash);

        let acct = decode_account(&blob).unwrap();
        assert_eq!(
            acct,
            Account {
                nonce: 0,
                balance: 0,
                storage_root: sroot,
                code_hash: chash,
            }
        );
    }

    #[test]
    fn decode_account_with_values() {
        // nonce = 1 (0x01), balance = 0x0100 (256) -> 0x82 0x01 0x00
        let sroot = [0xaau8; 32];
        let chash = [0xbbu8; 32];
        // payload: 0x01 (1) | 0x82 0x01 0x00 (3) | 0xa0..32 (33) | 0xa0..32 (33) = 70
        let mut blob = vec![0xf8, 70, 0x01, 0x82, 0x01, 0x00, 0xa0];
        blob.extend_from_slice(&sroot);
        blob.push(0xa0);
        blob.extend_from_slice(&chash);

        let acct = decode_account(&blob).unwrap();
        assert_eq!(acct.nonce, 1);
        assert_eq!(acct.balance, 256);
        assert_eq!(acct.storage_root, sroot);
        assert_eq!(acct.code_hash, chash);
    }

    #[test]
    fn encode_account_roundtrips() {
        for acct in [
            Account { nonce: 0, balance: 0, storage_root: [0x11; 32], code_hash: [0x22; 32] },
            Account { nonce: 1, balance: 256, storage_root: [0xaa; 32], code_hash: [0xbb; 32] },
            Account { nonce: u64::MAX, balance: u128::MAX, storage_root: [0; 32], code_hash: [0xff; 32] },
        ] {
            let blob = encode_account(&acct);
            assert_eq!(decode_account(&blob).unwrap(), acct);
        }
    }
}
