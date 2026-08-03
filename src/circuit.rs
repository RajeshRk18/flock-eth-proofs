//! A small boolean-circuit builder that lowers to flock's `BlockR1cs`.
//!
//! Encoding (the "only-ANDs" form forced by `C = I`, see ARCHITECTURE.md):
//!   * column 0 is a **constant-1** wire (pinned via `const_pin`), so circuits
//!     can use constants (Keccak's ι round constants need this);
//!   * a **committed wire** is a free input (identity row `z=z·z`) or an AND-gate
//!     output (`z = a·b`);
//!   * an **XOR / linear** value is *not* committed — it is a set of committed
//!     columns (XOR over GF(2), column 0 contributing a constant 1) substituted
//!     into the A/B rows of the AND gates that consume it.
//!
//! The whole statement lives in ONE base block, replicated across all
//! `n_outer ≥ 8` blocks (identical witness) so `const_pin` holds in every block.
//! Linking/equalities are therefore all *within* one block (by construction).

use std::collections::BTreeSet;
use std::sync::OnceLock;

use flock_prover::r1cs::{BlockR1cs, SparseBinaryMatrix};

/// A linear (XOR) combination of committed wire columns over GF(2). Column 0 is
/// the constant-1 wire, so including it contributes a constant `1`.
pub type Lin = BTreeSet<usize>;

pub const CONST_COL: usize = 0;

/// A committed wire's definition (column `1 + its index`; column 0 is const-1).
enum Wire {
    /// Free input (identity row `z = z·z`).
    Input,
    /// AND gate `z = (⊕a)·(⊕b)`, carrying the a-cols and b-cols.
    And(Vec<usize>, Vec<usize>),
}

#[derive(Default)]
pub struct Circuit {
    n_inputs: usize,
    /// Wires in a SINGLE monotonic column order (col = `1 + index`), inputs and
    /// gate outputs sharing one counter. This is deliberate: numbering inputs by
    /// `1 + n_inputs` and gates by `1 + n_inputs + gate_idx` (the old scheme)
    /// only agrees when every input is allocated before every gate. Chained
    /// sub-circuits interleave the two (input → gate → input …), which collided
    /// column numbers. One counter makes allocation order irrelevant.
    wires: Vec<Wire>,
}

/// The lowered R1CS plus the dimensions chosen for it.
pub struct Lowered {
    pub r1cs: BlockR1cs,
    pub k: usize,
    pub width: usize,
    pub k_log: usize,
    pub n_log: usize,
    pub m: usize,
}

impl Circuit {
    pub fn new() -> Self {
        Self::default()
    }

    /// Constant 1.
    pub fn one() -> Lin {
        BTreeSet::from([CONST_COL])
    }
    /// Constant 0.
    pub fn zero() -> Lin {
        BTreeSet::new()
    }

    /// Allocate a fresh free input wire.
    pub fn input(&mut self) -> Lin {
        let c = 1 + self.wires.len();
        self.wires.push(Wire::Input);
        self.n_inputs += 1;
        BTreeSet::from([c])
    }

    pub fn n_inputs(&self) -> usize {
        self.n_inputs
    }

    /// `a XOR b`.
    pub fn xor(&self, a: &Lin, b: &Lin) -> Lin {
        a.symmetric_difference(b).copied().collect()
    }

    pub fn xor_many<'a>(&self, parts: impl IntoIterator<Item = &'a Lin>) -> Lin {
        let mut acc = Lin::new();
        for p in parts {
            acc = acc.symmetric_difference(p).copied().collect();
        }
        acc
    }

    /// `NOT a` = `a XOR 1`.
    pub fn not(&self, a: &Lin) -> Lin {
        self.xor(a, &Self::one())
    }

    /// `a AND b` — allocates a fresh committed output wire.
    pub fn and(&mut self, a: &Lin, b: &Lin) -> Lin {
        let o = 1 + self.wires.len();
        self.wires
            .push(Wire::And(a.iter().copied().collect(), b.iter().copied().collect()));
        BTreeSet::from([o])
    }

    /// Commit a linear value to a fresh single-column wire: `w = a·1 = a`.
    ///
    /// This "linearizes" a large XOR set back to a single committed column. In
    /// the only-ANDs encoding, XOR values are carried symbolically and grow
    /// across rounds; committing at layer/round boundaries bounds that growth
    /// (each `keccak_f` call over freshly-committed inputs stays as cheap as the
    /// single-block case, instead of compounding across chained calls).
    pub fn commit(&mut self, a: &Lin) -> Lin {
        // A single already-committed column needs no gate.
        if a.len() <= 1 {
            return a.clone();
        }
        self.and(a, &Self::one())
    }

    /// Total committed wires (const + inputs + gate outputs).
    pub fn width(&self) -> usize {
        1 + self.wires.len()
    }

    pub fn build(&self) -> Lowered {
        // Default: minimal m (m >= 14) for the cheap BaseFold unit tests.
        self.build_min_m(14)
    }

    /// Lower with a target minimum `m`. The Ligerito backend needs `m >= 22`
    /// (embedded configs start at m22), so the storage proof calls
    /// `build_min_m(22)`; the small unit tests keep the default (14).
    pub fn build_min_m(&self, min_m: usize) -> Lowered {
        let width = self.width();
        let k_log = (width.next_power_of_two().trailing_zeros() as usize).max(6);
        let k = 1usize << k_log;
        // zerocheck needs m >= K_SKIP(6)+N_INNER(7)=13; keep n_outer >= 8.
        let n_log = min_m.saturating_sub(k_log).max(3);
        let m = k_log + n_log;

        let mut a = vec![vec![]; k];
        let mut b = vec![vec![]; k];
        // const wire (col 0): identity row; const_pin forces it to 1.
        a[CONST_COL] = vec![CONST_COL];
        b[CONST_COL] = vec![CONST_COL];
        for (i, w) in self.wires.iter().enumerate() {
            let col = 1 + i;
            match w {
                Wire::Input => {
                    a[col] = vec![col];
                    b[col] = vec![col];
                }
                Wire::And(av, bv) => {
                    a[col] = av.clone();
                    b[col] = bv.clone();
                }
            }
        }
        for (c, (ar, br)) in a.iter_mut().zip(b.iter_mut()).enumerate().skip(width) {
            *ar = vec![c];
            *br = vec![c];
        }

        let mat = |rows: Vec<Vec<usize>>| SparseBinaryMatrix {
            num_rows: k,
            num_cols: k,
            rows,
        };
        let identity = mat((0..k).map(|i| vec![i]).collect());
        let r1cs = BlockR1cs {
            m,
            k_log,
            k_skip: k_log.min(6),
            useful_bits: k,
            a_0: mat(a),
            b_0: mat(b),
            c_0: identity,
            const_pin: Some(CONST_COL),
            digest_cache: OnceLock::new(),
            csc_cache: OnceLock::new(),
        };
        Lowered {
            r1cs,
            k,
            width,
            k_log,
            n_log,
            m,
        }
    }

    /// Evaluate the base block for `inputs` and return per-wire values (length `k`).
    pub fn eval(&self, inputs: &[bool], k: usize) -> Vec<bool> {
        assert_eq!(inputs.len(), self.n_inputs, "input count");
        let mut val = vec![false; k];
        val[CONST_COL] = true;
        let comb = |set: &[usize], val: &[bool]| set.iter().fold(false, |acc, &c| acc ^ val[c]);
        let mut in_idx = 0;
        for (i, w) in self.wires.iter().enumerate() {
            let col = 1 + i;
            match w {
                Wire::Input => {
                    val[col] = inputs[in_idx];
                    in_idx += 1;
                }
                Wire::And(av, bv) => {
                    val[col] = comb(av, &val) & comb(bv, &val);
                }
            }
        }
        val
    }

    /// Read a `Lin`'s value from an evaluated base block.
    pub fn read(lin: &Lin, val: &[bool]) -> bool {
        lin.iter().fold(false, |acc, &c| acc ^ val[c])
    }

    /// Full witness: the base block replicated across all `n_outer` blocks (so
    /// `const_pin` holds everywhere).
    pub fn witness(&self, inputs: &[bool], low: &Lowered) -> Vec<bool> {
        let val = self.eval(inputs, low.k);
        let n_outer = 1usize << low.n_log;
        let mut z = vec![false; low.r1cs.n()];
        for o in 0..n_outer {
            z[o * low.k..(o + 1) * low.k].copy_from_slice(&val);
        }
        z
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use flock_prover::challenger::FsChallenger;
    use flock_prover::pcs::{self, PcsParams};
    use flock_prover::prover::prove;
    use flock_prover::verifier::verify;

    #[test]
    fn builds_proves_and_verifies_a_small_circuit() {
        // t = a·b ; u = t·a ; w = (a⊕b⊕1)·c   (exercises XOR + a constant)
        let mut c = Circuit::new();
        let a = c.input();
        let b = c.input();
        let cc = c.input();
        let t = c.and(&a, &b);
        let _u = c.and(&t, &a);
        let x = c.xor_many([&a, &b, &Circuit::one()]);
        let _w = c.and(&x, &cc);

        let low = c.build();
        let z = c.witness(&[true, false, true], &low); // a=1,b=0,c=1
        assert!(low.r1cs.satisfies(&z), "honest witness satisfies");

        let pcs_params = PcsParams {
            m: low.m,
            log_inv_rate: 1,
            log_batch_size: 5,
            profile: Default::default(),
        };
        let mut chp = FsChallenger::new(b"flock-eth-proofs/circuit");
        let zp = pcs::pack_witness(&z, low.m);
        let (proof, commitment, _) = prove(&low.r1cs, &zp, &pcs_params, &mut chp);
        let mut chv = FsChallenger::new(b"flock-eth-proofs/circuit");
        let lc = low.r1cs.sparse_lincheck_circuit();
        verify(&low.r1cs, &commitment, &proof, &lc, &mut chv).expect("verify ok");

        let mut bad = z.clone();
        bad[low.width - 1] ^= true;
        assert!(!low.r1cs.satisfies(&bad));
    }
}
