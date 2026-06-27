//! Keccak-256 sponge that also emits the per-block **Keccak-f[1600] permutation
//! trace**, so each permutation can be re-proved by Flock.
//!
//! Ethereum's `keccak256` is the original Keccak (domain byte `0x01`, *not*
//! SHA3's `0x06`) with rate `r = 1088` bits = 136 bytes. Absorbing a message:
//!
//!   state = 0
//!   for each 136-byte padded block:
//!       state[0..17] ^= block (little-endian bytes into lanes 0..16)
//!       state = keccak_f(state)
//!   digest = first 32 bytes of the final state
//!
//! The lane layout (`lane = x + 5y`, byte `i` → lane `i/8` bit `8*(i%8)`) matches
//! both `tiny_keccak::keccakf` and Flock's `state_to_lanes`/`lanes_to_state`, so
//! the `input` lanes captured here can be handed straight to Flock's prover.

use tiny_keccak::keccakf;

/// Rate of keccak-256 in bytes (1088 bits).
pub const RATE_BYTES: usize = 136;

/// One absorbed block's permutation: the state right after the XOR-absorb (the
/// input to `keccak_f`) and the permuted result.
#[derive(Debug, Clone, Copy)]
pub struct Perm {
    pub input: [u64; 25],
    pub output: [u64; 25],
}

/// keccak-256 pad10*1 to a multiple of the rate (domain byte `0x01`).
fn pad(msg: &[u8]) -> Vec<u8> {
    let blocks = msg.len() / RATE_BYTES + 1;
    let target = blocks * RATE_BYTES;
    let mut m = msg.to_vec();
    m.resize(target, 0);
    m[msg.len()] ^= 0x01;
    m[target - 1] ^= 0x80;
    m
}

/// Compute `keccak256(msg)` and the permutation trace it required.
pub fn keccak256_trace(msg: &[u8]) -> ([u8; 32], Vec<Perm>) {
    let padded = pad(msg);
    let mut state = [0u64; 25];
    let mut perms = Vec::with_capacity(padded.len() / RATE_BYTES);

    for block in padded.chunks_exact(RATE_BYTES) {
        for (i, &b) in block.iter().enumerate() {
            state[i / 8] ^= (b as u64) << (8 * (i % 8));
        }
        let input = state;
        keccakf(&mut state);
        perms.push(Perm {
            input,
            output: state,
        });
    }

    let mut digest = [0u8; 32];
    for (i, d) in digest.iter_mut().enumerate() {
        *d = (state[i / 8] >> (8 * (i % 8))) as u8;
    }
    (digest, perms)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak256;

    #[test]
    fn trace_digest_matches_keccak256() {
        for msg in [
            &b""[..],
            &b"flock"[..],
            &[0xABu8; 135], // one byte short of a block → single block
            &[0xCDu8; 136], // exactly one block → padding spills to a 2nd block
            &[0x11u8; 532], // a fat MPT branch node → 4 blocks
        ] {
            let (digest, perms) = keccak256_trace(msg);
            assert_eq!(digest, keccak256(msg), "len {}", msg.len());
            let expected_blocks = msg.len() / RATE_BYTES + 1;
            assert_eq!(perms.len(), expected_blocks, "block count len {}", msg.len());
            // Sponge chaining: each block's input = previous output XOR next block
            // in the rate (capacity carried through unchanged).
            for w in perms.windows(2) {
                for lane in 17..25 {
                    assert_eq!(w[1].input[lane], w[0].output[lane], "capacity carry");
                }
            }
        }
    }
}
