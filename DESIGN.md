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
2. ✅ Circuit builder (only-ANDs: free inputs, AND gates, XOR via row substitution,
   `const1`) → lower to `BlockR1cs` + witness (`circuit.rs`).
3. ✅ Keccak-f[1600] as a sub-circuit; validated vs `tiny_keccak::keccakf`.
4. ✅ Keccak-256 sponge (multi-block) → `keccak256(node)` digest wires
   (`keccak_circuit.rs`), validated vs `crate::keccak256`.
5. ✅ MPT path: link-by-construction (each on-path child slot wired to the child's
   in-circuit digest) + **nibble-derived offsets** + **extension partial-path
   checks** + **native leaf reconstruction** (`storage_circuit.rs`). The routing is
   a *native* walk over the authenticated node framing rather than an in-circuit
   mux — sound because the root binding forces the hashed nodes equal to the real
   trie nodes (so the walk runs against the real trie). Handles branch / extension /
   hashed leaf / inlined leaf / arbitrary depth, for storage *and* account proofs.
6. ✅ Public binding of the root digest via fold + ρ-sumcheck folded into ONE
   Ligerito opening (`flock_bind.rs` / `flock_storage.rs`). The leaf and every
   framing/nibble constant are baked into the (public) R1CS instance, so a wrong
   `(key, value)` is a different instance the committed witness cannot satisfy.
7. ✅ Prove + verify end-to-end on the real mainnet WETH fixture — storage slot and
   account (`tests/flock_inclusion.rs`).

The result is a sound, no-compromise in-circuit MPT-inclusion verifier for storage
and account proofs (inclusion only; trie structure is public — not ZK). Perf is
secondary (matrix Keccak is denser than flock's walker, fine for correctness).
