//! Keccak-f[1600] as an in-circuit sub-circuit over the only-ANDs [`Circuit`].
//!
//! χ is the only nonlinear layer — `a[x] = b[x] ⊕ b[x+2] ⊕ (b[x+1]·b[x+2])`
//! (the NOT folds into the XOR) — so exactly **one AND per state bit**, 38 400
//! per call. θ/ρ/π/ι are F₂-linear and live in the XOR-set wires. Bit layout
//! matches `tiny_keccak::keccakf`: flat index `(x + 5y)·64 + z` ↔ lane `x+5y`
//! bit `z`. Validated against `tiny_keccak` below.

use crate::circuit::{Circuit, Lin};

/// Keccak round constants.
pub const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808A,
    0x8000000080008000,
    0x000000000000808B,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008A,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000A,
    0x000000008000808B,
    0x800000000000008B,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800A,
    0x800000008000000A,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

/// ρ rotation offsets, indexed `RHO[x][y]`.
pub const RHO: [[u32; 5]; 5] = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
];

#[inline]
fn idx(x: usize, y: usize, z: usize) -> usize {
    (x + 5 * y) * 64 + z
}

/// Apply Keccak-f[1600] to 1600 input wires; returns the 1600 output wires.
pub fn keccak_f(c: &mut Circuit, input: &[Lin]) -> Vec<Lin> {
    assert_eq!(input.len(), 1600);
    let mut a: Vec<Lin> = input.to_vec();

    for &rc in RC.iter() {
        // θ
        let mut col = vec![Circuit::zero(); 5 * 64];
        for x in 0..5 {
            for z in 0..64 {
                let parts: Vec<Lin> = (0..5).map(|y| a[idx(x, y, z)].clone()).collect();
                col[x * 64 + z] = c.xor_many(parts.iter());
            }
        }
        let mut d = vec![Circuit::zero(); 5 * 64];
        for x in 0..5 {
            for z in 0..64 {
                let xm = (x + 4) % 5;
                let xp = (x + 1) % 5;
                let zr = (z + 63) % 64; // rot(C[x+1], 1): bit z ← bit z-1
                d[x * 64 + z] = c.xor(&col[xm * 64 + z], &col[xp * 64 + zr]);
            }
        }
        for x in 0..5 {
            for y in 0..5 {
                for z in 0..64 {
                    a[idx(x, y, z)] = c.xor(&a[idx(x, y, z)], &d[x * 64 + z]);
                }
            }
        }

        // ρ + π:  B[y][(2x+3y)%5] = rot(A[x][y], RHO[x][y])
        let mut b = vec![Circuit::zero(); 1600];
        for x in 0..5 {
            for y in 0..5 {
                let r = (RHO[x][y] % 64) as usize;
                let bx = y;
                let by = (2 * x + 3 * y) % 5;
                for z in 0..64 {
                    let sz = (z + 64 - r) % 64; // rot left by r
                    b[idx(bx, by, z)] = a[idx(x, y, sz)].clone();
                }
            }
        }

        // χ:  a[x] = b[x] ⊕ b[x+2] ⊕ (b[x+1] · b[x+2])
        for y in 0..5 {
            for x in 0..5 {
                for z in 0..64 {
                    let b0 = b[idx(x, y, z)].clone();
                    let b1 = b[idx((x + 1) % 5, y, z)].clone();
                    let b2 = b[idx((x + 2) % 5, y, z)].clone();
                    let and = c.and(&b1, &b2);
                    a[idx(x, y, z)] = c.xor_many([&b0, &b2, &and]);
                }
            }
        }

        // ι:  a[0][0] ⊕= RC[round]
        for z in 0..64 {
            if (rc >> z) & 1 == 1 {
                let w = a[idx(0, 0, z)].clone();
                a[idx(0, 0, z)] = c.not(&w);
            }
        }

        // Commit the round output so each wire is a single committed column.
        // Without this the symbolic XOR sets (θ/χ carried by `Lin`) grow every
        // round and compound across chained keccak_f calls, blowing up the
        // matrix row sizes and prover cost. Committing bounds every round to the
        // cost of one linear layer over freshly-committed inputs.
        for wire in a.iter_mut() {
            *wire = c.commit(wire);
        }
    }
    a
}

/// In-circuit `keccak256` of a single-block message (≤ 135 bytes, which covers
/// MPT leaf / small nodes). `msg_bits[i*8 + j]` is bit `j` (LSB-first) of message
/// byte `i`. Returns the 256 digest wires; digest byte `i` bit `j` is at output
/// index `(i/8)*64 + 8*(i%8) + j`.
pub fn keccak256_one_block(c: &mut Circuit, msg_bits: &[Lin], n_bytes: usize) -> Vec<Lin> {
    assert!(n_bytes <= 135, "single-block keccak256 needs <= 135 message bytes");
    assert_eq!(msg_bits.len(), n_bytes * 8);

    // Absorb the message into the rate (lanes 0..16); capacity stays 0.
    let mut state = vec![Circuit::zero(); 1600];
    for i in 0..n_bytes {
        let lane = i / 8;
        for j in 0..8 {
            let z = 8 * (i % 8) + j;
            state[lane * 64 + z] = msg_bits[i * 8 + j].clone();
        }
    }
    // pad10*1 (keccak): byte n_bytes |= 0x01, byte 135 |= 0x80.
    {
        let i = n_bytes;
        state[(i / 8) * 64 + 8 * (i % 8)] = Circuit::one(); // 0x01, bit 0
    }
    {
        let i = 135;
        let z = 8 * (i % 8) + 7; // 0x80, bit 7
        let cur = state[(i / 8) * 64 + z].clone();
        state[(i / 8) * 64 + z] = c.xor(&cur, &Circuit::one());
    }

    let out = keccak_f(c, &state);
    out[0..256].to_vec()
}

/// In-circuit `keccak256` for an arbitrary-length message (multi-block sponge).
/// Absorbs 136-byte blocks into the rate (lanes 0..16); the capacity carries
/// through `keccak_f`. `msg_bits[i*8+j]` is bit `j` (LSB) of message byte `i`.
pub fn keccak256_full(c: &mut Circuit, msg_bits: &[Lin], n_bytes: usize) -> Vec<Lin> {
    assert_eq!(msg_bits.len(), n_bytes * 8);
    let n_blocks = n_bytes / 136 + 1;
    let total = n_blocks * 136;
    let bit_at = |gb: usize, j: usize| -> Lin {
        if gb < n_bytes {
            msg_bits[gb * 8 + j].clone()
        } else if (gb == n_bytes && j == 0) || (gb == total - 1 && j == 7) {
            Circuit::one() // pad10*1: 0x01 at the start, 0x80 at the last byte
        } else {
            Circuit::zero()
        }
    };
    let mut state = vec![Circuit::zero(); 1600];
    for blk in 0..n_blocks {
        for i in 0..136 {
            let gb = blk * 136 + i;
            let lane = i / 8;
            for j in 0..8 {
                let z = 8 * (i % 8) + j;
                let cur = state[lane * 64 + z].clone();
                state[lane * 64 + z] = c.xor(&cur, &bit_at(gb, j));
            }
        }
        state = keccak_f(c, &state);
    }
    state[0..256].to_vec()
}

/// Reorder a 256-bit Keccak digest from lane order (`(b/8)*64 + 8*(b%8) + bit`)
/// into byte-major order (`8*byte + bit`). Take digest wires through this so
/// callers never need to know the lane layout.
pub fn byte_major(raw: &[Lin]) -> Vec<Lin> {
    (0..32)
        .flat_map(|b| (0..8).map(move |j| (b, j)))
        .map(|(b, j)| raw[(b / 8) * 64 + 8 * (b % 8) + j].clone())
        .collect()
}

/// `1` iff the unsigned value of `bits` (LSB-first) is `>= t` — a borrow-subtract
/// comparator (no final borrow ⇒ `>=`). `t` must fit in `bits.len()` bits.
pub(crate) fn ge_const(c: &mut Circuit, bits: &[Lin], t: usize) -> Lin {
    let mut borrow = Circuit::zero();
    for (i, v) in bits.iter().enumerate() {
        let ti = (t >> i) & 1 == 1;
        let nv = c.not(v);
        // borrow_out = (¬v ∧ (ti ∨ borrow)) ∨ (ti ∧ borrow)
        let ti_or_b = if ti { Circuit::one() } else { borrow.clone() };
        let a = c.and(&nv, &ti_or_b);
        let ti_and_b = if ti { borrow.clone() } else { Circuit::zero() };
        let ab = c.and(&a, &ti_and_b);
        borrow = c.xor(&c.xor(&a, &ti_and_b), &ab); // a ∨ ti_and_b
    }
    c.not(&borrow)
}

/// In-circuit `keccak256` of a message whose **length is a witness** (`len_bits`,
/// LSB-first), laid out in a fixed `maxblocks * 136`-byte buffer. This is what
/// lets a node be hashed without revealing its byte length: the buffer (and hence
/// the R1CS shape) is a fixed size; only the real prefix is absorbed.
///
/// The pad10*1 rule is applied at the witness position `L`: `0x01` at byte `L`,
/// `0x80` at the last byte of the block containing `L` (they combine to `0x81` if
/// `L` is that byte). Every block is permuted (fixed shape) and its squeeze
/// snapshotted; the digest is the snapshot after block `floor(L/136)`.
pub fn keccak256_var(
    c: &mut Circuit,
    msg_bits: &[Lin],
    len_bits: &[Lin],
    maxblocks: usize,
) -> Vec<Lin> {
    let maxbytes = maxblocks * 136;
    assert_eq!(msg_bits.len(), maxbytes * 8);

    // One-hot selector of the last block, `floor(L/136)`.
    let ge: Vec<Lin> = (1..maxblocks).map(|b| ge_const(c, len_bits, 136 * b)).collect();
    let blk_sel: Vec<Lin> = (0..maxblocks)
        .map(|b| {
            if maxblocks == 1 {
                Circuit::one()
            } else if b == 0 {
                c.not(&ge[0])
            } else if b == maxblocks - 1 {
                ge[b - 1].clone()
            } else {
                let nge = c.not(&ge[b]);
                c.and(&ge[b - 1], &nge)
            }
        })
        .collect();

    // Per-byte flags: is_msg[gb] = L > gb; is_pad_start[gb] = (L == gb).
    let is_msg: Vec<Lin> = (0..maxbytes).map(|gb| ge_const(c, len_bits, gb + 1)).collect();
    let is_pad_start: Vec<Lin> = (0..maxbytes)
        .map(|gb| {
            let prev = if gb == 0 { Circuit::one() } else { is_msg[gb - 1].clone() };
            let ncur = c.not(&is_msg[gb]);
            c.and(&prev, &ncur)
        })
        .collect();

    let mut state = vec![Circuit::zero(); 1600];
    let mut squeezes: Vec<Vec<Lin>> = Vec::with_capacity(maxblocks);
    for blk in 0..maxblocks {
        for i in 0..136 {
            let gb = blk * 136 + i;
            let lane = i / 8;
            for j in 0..8 {
                let z = 8 * (i % 8) + j;
                // absorbed bit = (is_msg ∧ msg) ⊕ (is_pad_start, j==0) ⊕ (is_pad_end, j==7)
                let mut bit = c.and(&is_msg[gb], &msg_bits[gb * 8 + j]);
                if j == 0 {
                    bit = c.xor(&bit, &is_pad_start[gb]);
                }
                if j == 7 && (gb + 1) % 136 == 0 {
                    let b = (gb + 1) / 136 - 1; // this block's last byte
                    bit = c.xor(&bit, &blk_sel[b]); // 0x80 only if b is the last block
                }
                let idx = lane * 64 + z;
                let cur = state[idx].clone();
                state[idx] = c.xor(&cur, &bit);
            }
        }
        state = keccak_f(c, &state);
        squeezes.push(state[0..256].to_vec());
    }

    // Defense-in-depth: for L >= maxbytes the padding above degenerates (no 0x01
    // domain byte), so force the digest to all-zero — which can never equal a real
    // Keccak output, breaking any chain that tries to over-run the buffer.
    let over_max = ge_const(c, len_bits, maxbytes);
    let ok = c.not(&over_max);

    // Digest = squeeze after the selected (last) block.
    (0..256)
        .map(|i| {
            let mut acc = Circuit::zero();
            for b in 0..maxblocks {
                let t = c.and(&blk_sel[b], &squeezes[b][i]);
                acc = c.xor(&acc, &t);
            }
            c.and(&acc, &ok)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Circuit;
    use crate::keccak256;
    use flock_prover::challenger::FsChallenger;
    use flock_prover::pcs::{self, PcsParams};
    use flock_prover::prover::prove;
    use flock_prover::verifier::verify;
    use tiny_keccak::keccakf;

    fn lanes_to_bits(l: &[u64; 25]) -> Vec<bool> {
        let mut v = vec![false; 1600];
        for (lane, &word) in l.iter().enumerate() {
            for z in 0..64 {
                v[lane * 64 + z] = (word >> z) & 1 == 1;
            }
        }
        v
    }

    #[test]
    fn keccak_f_matches_tiny_keccak_and_proves() {
        let mut lanes = [0u64; 25];
        for (i, w) in lanes.iter_mut().enumerate() {
            *w = 0x0123456789abcdefu64.wrapping_mul(i as u64 + 1) ^ (i as u64);
        }
        let in_bits = lanes_to_bits(&lanes);
        let mut expected = lanes;
        keccakf(&mut expected);
        let exp_bits = lanes_to_bits(&expected);

        let mut c = Circuit::new();
        let inputs: Vec<Lin> = (0..1600).map(|_| c.input()).collect();
        let out = keccak_f(&mut c, &inputs);

        let low = c.build();
        // Output wires must match the reference permutation bit-for-bit.
        let val = c.eval(&in_bits, low.k);
        for (j, ob) in exp_bits.iter().enumerate() {
            assert_eq!(Circuit::read(&out[j], &val), *ob, "output bit {j}");
        }

        // The R1CS is satisfied, and proves+verifies through flock.
        let z = c.witness(&in_bits, &low);
        assert!(low.r1cs.satisfies(&z), "keccak-f R1CS satisfied");

        let pcs_params = PcsParams {
            m: low.m,
            log_inv_rate: 1,
            log_batch_size: 5,
            profile: Default::default(),
        };
        let mut chp = FsChallenger::new(b"flock-eth-proofs/keccak-f");
        let zp = pcs::pack_witness(&z, low.m);
        let (proof, commitment, _) = prove(&low.r1cs, &zp, &pcs_params, &mut chp);
        let mut chv = FsChallenger::new(b"flock-eth-proofs/keccak-f");
        let lc = low.r1cs.sparse_lincheck_circuit();
        verify(&low.r1cs, &commitment, &proof, &lc, &mut chv).expect("keccak-f proof verifies");
    }

    #[test]
    fn keccak256_one_block_matches_reference() {
        let msg: Vec<u8> = (0..70u8).collect(); // 70-byte single-block message
        let mut c = Circuit::new();
        let bits: Vec<Lin> = (0..msg.len() * 8).map(|_| c.input()).collect();
        let out = keccak256_one_block(&mut c, &bits, msg.len());

        let low = c.build();
        let mut in_bits = vec![false; msg.len() * 8];
        for (i, &byte) in msg.iter().enumerate() {
            for j in 0..8 {
                in_bits[i * 8 + j] = (byte >> j) & 1 == 1;
            }
        }
        let val = c.eval(&in_bits, low.k);
        let expected = keccak256(&msg);
        for (i, &ei) in expected.iter().enumerate() {
            for j in 0..8 {
                let oi = (i / 8) * 64 + 8 * (i % 8) + j;
                assert_eq!(
                    Circuit::read(&out[oi], &val),
                    (ei >> j) & 1 == 1,
                    "digest byte {i} bit {j}"
                );
            }
        }
        let z = c.witness(&in_bits, &low);
        assert!(low.r1cs.satisfies(&z), "keccak256 sponge R1CS satisfied");
    }

    #[test]
    fn keccak256_var_matches_reference() {
        // Variable (witness) length within a fixed 4-block (544-byte) buffer.
        let maxblocks = 4usize;
        let maxbytes = maxblocks * 136;
        for len in [1usize, 67, 135, 136, 137, 200, 271, 272, 408, 532, 543] {
            let msg: Vec<u8> = (0..len).map(|i| (i * 31 + 7) as u8).collect();
            let mut c = Circuit::new();
            let msg_wires: Vec<Lin> = (0..maxbytes * 8).map(|_| c.input()).collect();
            let len_wires: Vec<Lin> = (0..11).map(|_| c.input()).collect();
            let out = keccak256_var(&mut c, &msg_wires, &len_wires, maxblocks);

            let low = c.build();
            let mut in_bits = vec![false; maxbytes * 8 + 11];
            for (i, &b) in msg.iter().enumerate() {
                for j in 0..8 {
                    in_bits[i * 8 + j] = (b >> j) & 1 == 1;
                }
            }
            for t in 0..11 {
                in_bits[maxbytes * 8 + t] = (len >> t) & 1 == 1;
            }
            let val = c.eval(&in_bits, low.k);
            let expected = keccak256(&msg);
            for (i, &ei) in expected.iter().enumerate() {
                for j in 0..8 {
                    let oi = (i / 8) * 64 + 8 * (i % 8) + j;
                    assert_eq!(
                        Circuit::read(&out[oi], &val),
                        (ei >> j) & 1 == 1,
                        "len {len} digest byte {i} bit {j}"
                    );
                }
            }
            assert!(low.r1cs.satisfies(&c.witness(&in_bits, &low)), "len {len} satisfies");
        }
    }

    #[test]
    fn keccak256_multiblock_matches_reference() {
        // 136 = exact block (forces a full pad block); 532 = a real branch node.
        for len in [136usize, 200, 532] {
            let msg: Vec<u8> = (0..len).map(|i| (i * 7 + 1) as u8).collect();
            let mut c = Circuit::new();
            let bits: Vec<Lin> = (0..len * 8).map(|_| c.input()).collect();
            let out = keccak256_full(&mut c, &bits, len);

            let low = c.build();
            let mut in_bits = vec![false; len * 8];
            for (i, &b) in msg.iter().enumerate() {
                for j in 0..8 {
                    in_bits[i * 8 + j] = (b >> j) & 1 == 1;
                }
            }
            let val = c.eval(&in_bits, low.k);
            let expected = keccak256(&msg);
            for (i, &ei) in expected.iter().enumerate() {
                for j in 0..8 {
                    let oi = (i / 8) * 64 + 8 * (i % 8) + j;
                    assert_eq!(
                        Circuit::read(&out[oi], &val),
                        (ei >> j) & 1 == 1,
                        "len {len} digest byte {i} bit {j}"
                    );
                }
            }
            assert!(low.r1cs.satisfies(&c.witness(&in_bits, &low)), "len {len} satisfies");
        }
    }
}
