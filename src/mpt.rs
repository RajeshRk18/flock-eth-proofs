//! Generic hexary Merkle–Patricia Trie proof verification.
//!
//! Given a trusted `root`, a `key`, and a `proof` (the list of RLP-encoded
//! nodes from the root down, as returned by `eth_getProof`), this walks the
//! path and returns:
//!   * `Ok(Some(value))` — an **inclusion** proof: `key` maps to `value`.
//!   * `Ok(None)`        — an **exclusion** proof: `key` is provably absent.
//!   * `Err(..)`         — the proof is malformed or does not link to `root`.
//!
//! ## What is actually being verified (the future Flock workload)
//!
//! Every parent→child edge is a Keccak link: a parent node embeds the 32-byte
//! `keccak256(rlp(child))`. We index the proof by `keccak256(node)` and follow
//! references, so a successful lookup *is* the hash check. In Flock terms:
//!   * `F` = one `keccak256(rlp(node))` evaluation (the bulk), and
//!   * `G` = the linear "child-hash sits at this offset in the parent" wiring
//!           plus the public direction nibbles — Flock's Merkle-path glue.

use std::collections::HashMap;

use crate::error::{MptError, Result};
use crate::keccak256;
use crate::nibbles::{bytes_to_nibbles, decode_compact};
use crate::rlp::{self, Rlp};

/// Where the walk goes next: a hash reference into the proof, or an embedded
/// (inlined, < 32 byte) child node carried directly inside its parent.
enum Next<'a> {
    Hash([u8; 32]),
    Embedded(Rlp<'a>),
}

/// Verify a Merkle–Patricia proof for `key` under `root`.
pub fn verify_proof(root: [u8; 32], key: &[u8], proof: &[Vec<u8>]) -> Result<Option<Vec<u8>>> {
    // Index nodes by their Keccak hash. A lookup succeeding is the link check:
    // to be reachable at hash `h`, a node must actually hash to `h`.
    let map: HashMap<[u8; 32], &[u8]> =
        proof.iter().map(|n| (keccak256(n), n.as_slice())).collect();

    let nibbles = bytes_to_nibbles(key);
    let mut pos = 0usize; // nibbles consumed so far
    let mut current = Next::Hash(root);

    // A 32-byte key is at most 64 nibbles deep; bound the walk generously so a
    // junk proof can never loop. (Hash links cannot cycle anyway.)
    for _ in 0..(nibbles.len() + 8) {
        let node = match current {
            Next::Hash(h) => {
                let bytes = map.get(&h).ok_or(MptError::ProofTooShort(pos))?;
                rlp::decode(bytes)?
            }
            Next::Embedded(node) => node,
        };

        let items = node.into_list()?;
        match items.len() {
            // ---- Extension or leaf: [ compact-path, value-or-child ] ----
            2 => {
                let mut it = items.into_iter();
                let path_item = it.next().unwrap();
                let next_item = it.next().unwrap();

                let (path, is_leaf) = decode_compact(path_item.as_bytes()?);
                let remaining = &nibbles[pos..];
                if remaining.len() < path.len() || remaining[..path.len()] != path[..] {
                    // The stored partial path diverges from the key ⇒ absent.
                    return Ok(None);
                }
                pos += path.len();

                if is_leaf {
                    return if pos == nibbles.len() {
                        Ok(Some(next_item.as_bytes()?.to_vec()))
                    } else {
                        // Leaf reached but key has more nibbles ⇒ absent.
                        Ok(None)
                    };
                }
                // Extension: descend into the referenced child.
                current = child_to_next(next_item)?;
            }

            // ---- Branch: 16 child slots + 1 value slot ----
            17 => {
                let mut items = items;
                if pos == nibbles.len() {
                    // Key terminates exactly at this branch ⇒ slot-16 value.
                    let v = items.swap_remove(16);
                    let vb = v.as_bytes()?;
                    return Ok(if vb.is_empty() { None } else { Some(vb.to_vec()) });
                }
                let nib = nibbles[pos] as usize; // 0..=15
                let child = items.swap_remove(nib);
                if child.is_empty_bytes() {
                    return Ok(None); // empty slot ⇒ absent
                }
                pos += 1;
                current = child_to_next(child)?;
            }

            n => return Err(MptError::BadNode(n, pos)),
        }
    }

    Err(MptError::DepthExceeded)
}

/// Interpret a parent's child reference: a 32-byte string is a hash link; a
/// nested list is an inlined (< 32 byte) child node.
fn child_to_next(child: Rlp<'_>) -> Result<Next<'_>> {
    match child {
        Rlp::Bytes(b) if b.len() == 32 => {
            let mut h = [0u8; 32];
            h.copy_from_slice(b);
            Ok(Next::Hash(h))
        }
        Rlp::Bytes(b) if b.is_empty() => {
            Err(MptError::Rlp("descended into empty child reference".into()))
        }
        Rlp::Bytes(b) => Err(MptError::Rlp(format!(
            "child reference is a {}-byte string (expected 32 or embedded node)",
            b.len()
        ))),
        list @ Rlp::List(_) => Ok(Next::Embedded(list)),
    }
}
