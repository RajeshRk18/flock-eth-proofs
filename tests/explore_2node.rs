//! Exploration: build a minimal 2-node storage trie (branch root -> leaf) and
//! dump its real structure, so the in-circuit storage statement is designed
//! against actual bytes. Run: `cargo test --release --test explore_2node -- --nocapture`

use std::sync::Arc;

use eth_trie::{EthTrie, MemoryDB, Trie};
use flock_eth_proofs::keccak256;
use flock_eth_proofs::rlp::{self, Rlp};

#[test]
fn dump_2node_branch_leaf() {
    // Storage trie key = keccak256(slot); value = rlp(word). Choose two slots
    // whose keys differ in the first nibble so the root is a branch and each
    // key's path is exactly [branch, leaf].
    let mut trie = EthTrie::new(Arc::new(MemoryDB::new(true)));
    let mut chosen: Option<([u8; 32], Vec<u8>, [u8; 32])> = None; // (key, leafval, slot)
    let mut count = 0;
    let mut first_nibbles = std::collections::HashSet::new();
    let mut slot = [0u8; 32];
    for s in 0u8..40 {
        slot[31] = s;
        let key = keccak256(&slot);
        let nib = key[0] >> 4;
        if !first_nibbles.insert(nib) {
            continue; // need distinct first nibbles
        }
        // storage value: 32-byte word, leading zeros stripped, then rlp'd.
        let word = [0x11u8 + s; 32];
        let leafval = rlp_bytes(&word);
        trie.insert(&key, &leafval).unwrap();
        if chosen.is_none() {
            chosen = Some((key, leafval.clone(), slot));
        }
        count += 1;
        if count >= 4 {
            break;
        }
    }
    let (key, _leafval, slot) = chosen.unwrap();
    let root = trie.root_hash().unwrap();
    let proof = trie.get_proof(&key).unwrap();

    println!("\n=== 2-node storage path ===");
    println!("slot            {}", hex(&slot));
    println!("key=keccak(slot) {}", hex(&key));
    println!("storage_root     {}", hex(&root.0));
    println!("proof nodes: {}", proof.len());
    for (i, node) in proof.iter().enumerate() {
        println!("\n-- node {i}: {} bytes, keccak={}", node.len(), hex(&keccak256(node)));
        let decoded = rlp::decode(node).unwrap();
        match &decoded {
            Rlp::List(items) => {
                println!("   list of {} items:", items.len());
                for (j, it) in items.iter().enumerate() {
                    match it {
                        Rlp::Bytes(b) => println!("     [{j:2}] bytes({}) {}", b.len(), hex(b)),
                        Rlp::List(l) => println!("     [{j:2}] list({})", l.len()),
                    }
                }
            }
            Rlp::Bytes(b) => println!("   bytes({})", b.len()),
        }
    }

    // The branch child index for our key = first nibble of key.
    let child_idx = key[0] >> 4;
    println!("\nchild index for our key (first nibble): {child_idx}");
    // Find the byte offset of that child's 32-byte hash inside the root node.
    let root_node = &proof[0];
    let leaf_hash = keccak256(&proof[1]);
    if let Some(pos) = find_subslice(root_node, &leaf_hash) {
        println!("leaf_hash appears in root_node at byte offset {pos}");
        println!("byte before it: 0x{:02x} (expect 0xa0)", root_node[pos - 1]);
    } else {
        println!("leaf_hash NOT found as a contiguous slice in root_node (inlined leaf?)");
    }
}

fn rlp_bytes(word: &[u8]) -> Vec<u8> {
    let stripped: Vec<u8> = {
        let first = word.iter().position(|&b| b != 0).unwrap_or(word.len());
        word[first..].to_vec()
    };
    // rlp of a byte string
    if stripped.len() == 1 && stripped[0] < 0x80 {
        stripped
    } else {
        let mut v = vec![0x80 + stripped.len() as u8];
        v.extend_from_slice(&stripped);
        v
    }
}

fn find_subslice(hay: &[u8], needle: &[u8]) -> Option<usize> {
    hay.windows(needle.len()).position(|w| w == needle)
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
