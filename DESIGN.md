# In-circuit Ethereum storage-proof verification with Flock

Goal: a **single Flock proof** that, given only public `(storage_root, slot, value)`,
attests an Ethereum storage proof is valid — the Keccak hashing **and** the
Merkle–Patricia linking enforced in-circuit, nothing soundness-critical done
natively.

This doc records the architecture, grounded in the flock-core/flock-prover API
(verified by reading the source).

## What flock's generic prover gives us (confirmed)

* `flock_prover::prover::prove(&BlockR1cs, &z_packed, &PcsParams, ch)` +
  `verifier::verify(&BlockR1cs, &commitment, &proof, &lc, ch)` prove/verify an
  **arbitrary boolean R1CS** of the shape `(A·z) ∘ (B·z) = z` where
  `A = I_{2^n_log} ⊗ A_0`, `B = I_{…} ⊗ B_0` are block-diagonal, `C = I`.
  Confirmed working from this crate (`tests/flock_custom_r1cs.rs`).
* `BlockR1cs` has all-`pub` fields; we build the matrices ourselves
  (`SparseBinaryMatrix` = per-row column lists, GF(2)).
* Witness: `pcs::pack_witness(&z_bool, m)`, `z_bool` indexed `[i_inner + i_outer·k]`.

## Hard constraints this imposes (the design must respect)

1. **`C = I`.** Every committed wire `z_r` is *defined* by its row: `z_r = (A_r·z)(B_r·z)`.
   - Identity row (`A_r=B_r={r}`) ⇒ `z_r·z_r = z_r` ⇒ **free input bit**.
   - Empty row ⇒ `0 = z_r` ⇒ **wire pinned to 0**.
   - Gate row (`A_r=lin_a`, `B_r=lin_b`) ⇒ `z_r = a·b` ⇒ **AND-gate output**.
   - ⇒ There are **no naked linear constraints**. Equality `x == y` cannot be a
     standalone row; it must be enforced **by construction** (define one side as
     `other · const1`) or via the **glue layer** (for public values).
2. **Block-diagonal `A,B`** — no constraint may couple wires across blocks. So the
   batched base circuit is one *self-contained* circuit, instanced `n_outer` times.
3. **`n_outer ≥ 8`** (power of two). A single statement is replicated across ≥8
   identical blocks (redundant but sound).
4. **`const_pin`** (the constant-1 wire) requires `1` in *every* block ⇒ all blocks
   identical (no zero padding when a const wire is used).
5. Keccak-f is **not** available as reusable matrices (welded into flock's walker);
   we build it ourselves as only-ANDs constraints (BLAKE3/SHA-2 *do* expose
   `build_matrices`, but Ethereum needs Keccak-256).

## Architecture (approach chosen)

One custom `BlockR1cs` encoding the whole storage statement, proved by the generic
prover; public values bound two ways.

* **Base circuit `F` per block = Keccak-f[1600], only-ANDs encoding.**
  χ is the only nonlinear layer: `a[x] = b[x] ⊕ b[x+2] ⊕ (b[x+1]·b[x+2])`
  (the NOT folds into an XOR, so **1 AND per state bit**, 38 400 ANDs / perm).
  θ, ρ, π, ι are F₂-linear ⇒ substituted into the A/B rows of downstream ANDs
  (no committed wires). ι's round constant is the only constant ⇒ needs `const1`.
  Each Keccak-f permutation on the path is one block (≈ flock's own batch shape,
  `k_log ≈ 16`); pad to `n_outer ≥ 8` with Keccak-f-on-zero blocks.

* **Sponge + linking — by construction, in the matrices.**
  - keccak-256(node) = absorb 136-byte blocks (XOR into rate, linear) → chain
    permutations → squeeze 256 bits (committed χ outputs of the last round).
  - child→parent link: the 32 bytes at the child's offset inside the parent are
    *defined as* `child_digest_bit · const1`, so they are forced equal **and**
    feed the parent's Keccak input — equality with no glue.
  - branch routing (offset depends on the key nibble): in-circuit **mux**
    (`out = Σ_i (nibble==i)·slot_i`), all ANDs.

* **Public binding — two mechanisms:**
  - bits known at build time (padding, RLP framing constants, the key nibbles
    derived from the *public* slot) are **baked into the matrices** — the R1CS
    instance is public, so a different `(slot)` is a different statement.
  - `storage_root` (== root-node digest) and `value` (== leaf payload) are bound
    with `PackedDirectClaim` over the committed witness, folded into the one PCS
    opening (the `chain.rs` / `merkle_path.rs` template: assert committed bits at a
    pinned point == public scalar). These are the only wires needing the glue.

## Build order (each step validated by `r1cs.satisfies` + native cross-check)

1. ✅ Generic custom-R1CS prove/verify works from this crate.
2. Circuit builder (only-ANDs: free inputs, AND gates, XOR via row substitution,
   `const1`) → lower to `BlockR1cs` + witness; test on a small boolean function.
3. Keccak-f[1600] as a sub-circuit; validate `r1cs.satisfies` on a real
   permutation (input/output from `tiny_keccak::keccakf`).
4. Keccak-256 sponge (pad + absorb + chain + squeeze) → `keccak256(node)` digest
   wires; validate vs `crate::keccak256`.
5. MPT path: linking-by-construction + branch mux + leaf value, over the real
   fixture's nodes; validate against the native `mpt::verify_proof`.
6. Public binding of `storage_root` / `value` via `PackedDirectClaim`.
7. Prove + verify end-to-end on the real mainnet fixture.

Steps 3–5 are the bulk (Keccak). The result is a sound, no-compromise in-circuit
storage-proof verifier; perf is secondary (matrix Keccak is denser than flock's
walker, which is fine for correctness).
