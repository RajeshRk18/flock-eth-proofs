//! `eth_getProof` JSON model, for loading real RPC responses.
//!
//! This lets us round-trip against live mainnet data once we have a fixture:
//! deserialize the response, then feed it to [`crate::account`]. Hex helpers
//! convert the `0x…` strings into the byte buffers the verifier consumes.

use serde::Deserialize;

use crate::error::{MptError, Result};

/// The result object of an `eth_getProof` JSON-RPC call.
#[derive(Debug, Clone, Deserialize)]
pub struct EthGetProof {
    pub address: String,
    #[serde(rename = "accountProof")]
    pub account_proof: Vec<String>,
    pub balance: String,
    #[serde(rename = "codeHash")]
    pub code_hash: String,
    pub nonce: String,
    #[serde(rename = "storageHash")]
    pub storage_hash: String,
    #[serde(rename = "storageProof")]
    pub storage_proof: Vec<StorageProofItem>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct StorageProofItem {
    pub key: String,
    pub value: String,
    pub proof: Vec<String>,
}

/// Decode a `0x`-prefixed (or bare) hex string into bytes.
pub fn unhex(s: &str) -> Result<Vec<u8>> {
    let s = s.strip_prefix("0x").unwrap_or(s);
    // serde gives odd-length quantities (e.g. nonce "0x1"); left-pad to even.
    if s.len() % 2 == 1 {
        let padded = format!("0{s}");
        return hex::decode(padded).map_err(|e| MptError::Hex(e.to_string()));
    }
    hex::decode(s).map_err(|e| MptError::Hex(e.to_string()))
}

/// Decode a `0x` hex string expected to be exactly 32 bytes.
pub fn unhex32(s: &str) -> Result<[u8; 32]> {
    let v = unhex(s)?;
    if v.len() != 32 {
        return Err(MptError::Hex(format!("expected 32 bytes, got {}", v.len())));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&v);
    Ok(out)
}

impl EthGetProof {
    /// The account proof nodes as raw RLP byte buffers.
    pub fn account_proof_bytes(&self) -> Result<Vec<Vec<u8>>> {
        self.account_proof.iter().map(|s| unhex(s)).collect()
    }

    /// The 20-byte account address.
    pub fn address_bytes(&self) -> Result<[u8; 20]> {
        let v = unhex(&self.address)?;
        if v.len() != 20 {
            return Err(MptError::Hex(format!("address is {} bytes", v.len())));
        }
        let mut out = [0u8; 20];
        out.copy_from_slice(&v);
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_minimal_response() {
        let json = r#"{
            "address": "0x0000000000000000000000000000000000000001",
            "accountProof": ["0xdead", "0xbeef"],
            "balance": "0x1",
            "codeHash": "0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
            "nonce": "0x0",
            "storageHash": "0x56e81f171bcac1d27c8d76d8e6c8e4f2f7e2b3e0c4f6f9a0123456789abcdef0",
            "storageProof": [
                {"key": "0x00", "value": "0x0", "proof": ["0xc0"]}
            ]
        }"#;
        let p: EthGetProof = serde_json::from_str(json).unwrap();
        assert_eq!(p.address_bytes().unwrap()[19], 1);
        assert_eq!(p.account_proof_bytes().unwrap(), vec![vec![0xde, 0xad], vec![0xbe, 0xef]]);
        // byte-decode (not quantity-decode): "0x0" -> "00" -> [0x00]
        assert_eq!(unhex(&p.nonce).unwrap(), vec![0x00]);
    }
}
