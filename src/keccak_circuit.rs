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

    for round in 0..24 {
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
            if (RC[round] >> z) & 1 == 1 {
                let w = a[idx(0, 0, z)].clone();
                a[idx(0, 0, z)] = c.not(&w);
            }
        }
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::Circuit;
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
}
