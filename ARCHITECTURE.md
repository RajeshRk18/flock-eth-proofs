# flock-eth-proofs — Architecture, Circuits, and Design Decisions

A single **Flock** proof that, from a public statement, attests an Ethereum
Merkle–Patricia-Trie (MPT) **inclusion** — a storage slot's value, or an
account's fields — with the Keccak hashing *and* the trie linking enforced
in-circuit, nothing soundness-critical done natively.

This document explains, bottom-up, every circuit we built, how to use them, and —
most importantly — **why** each decision was made given the constraints Flock
imposes. It is the consolidated reference for the whole crate.

---

## 1. The statement

For **storage**: given public `(storage_root, slot, value)`, prove the storage
trie under `storage_root` maps `keccak256(slot)` to `rlp(value)`.

For **accounts**: given `(state_root, address, account)`, prove the state trie
maps `keccak256(address)` to `rlp(account)` where
`account = [nonce, balance, storageRoot, codeHash]`.

Both are the same underlying statement — *MPT inclusion of a `keccak`-derived key*
— so one generic core handles both.

There are **two prover paths**, both sound, trading privacy for cost:

| | `flock_storage` (native-RLP) | `flock_rlp` (in-circuit-RLP) |
|---|---|---|
| RLP parse / nibble routing | native walk over public, hash-authenticated node templates | proven **in-circuit** (columnar scan + masked wiring) |
| Node bytes | public | **private witness** |
| Node byte-lengths | public | **hidden** (fixed buffer + variable-length Keccak) |
| What leaks | full node bytes | depth + node kinds + a 1-bit header class |
| Cost | cheapest | ~2× (fixed 4-block Keccak per node) |
| Use | public Ethereum proofs | privacy-preserving coprocessor |

---

## 2. The Flock substrate (what we build on)

Flock is a hash-based, post-quantum SNARK that proves **batched R1CS over GF(2)**
with a zerocheck + lincheck PIOP and a multilinear polynomial commitment
(Ligerito / BaseFold over `F₂¹²⁸`). It proves systems of the shape

```
(A · z) ∘ (B · z) = C · z ,   with  C = I ,   A = I_{2^n_log} ⊗ A₀ ,  B = I ⊗ B₀
```

`z` is a Boolean witness vector; `∘` is entrywise product (AND over GF(2)). `A, B`
are **block-diagonal**: one base block `A₀, B₀` of width `k = 2^k_log`, replicated
across `n_outer = 2^n_log` blocks. `m = k_log + n_log`.

**The four constraints this shape forces on us** (everything downstream follows):

1. **`C = I` ⇒ no naked linear constraints.** Every committed wire `z_r` is
   *defined* by its own row: `z_r = (A_r·z)(B_r·z)`.
   - identity row (`A_r = B_r = {r}`) ⇒ `z_r = z_r·z_r` ⇒ **a free input bit**;
   - gate row (`A_r = lin_a`, `B_r = lin_b`) ⇒ `z_r = a·b` ⇒ **an AND gate**.
   - You **cannot** write `x == y` as a standalone constraint. Equality is only
     achievable *by construction* (define one side as `other · 1`) or through the
     **glue layer** for public values (§3.3).
2. **Block-diagonal ⇒ one self-contained circuit.** No constraint couples wires
   across blocks; the whole statement lives in one base block, instanced
   `n_outer ≥ 8` times (redundant but sound).
3. **`const_pin`** (a wire forced to 1 in *every* block) is needed for constants
   (Keccak's ι round constants). It forces all blocks identical.
4. **Keccak-f is not exposed** as reusable Flock matrices (it's welded into
   Flock's internal walker). We build Keccak ourselves as R1CS constraints.

That last point is the pivotal architectural fork: **we author a custom
`BlockR1cs` and drive Flock's generic prover**, rather than using Flock's built-in
hash gadget. Everything in §3 is the machinery for doing that soundly and cheaply.

---

## 3. The circuit stack

```
 flock_storage.rs   flock_rlp.rs         ← end-to-end prove/verify (§3.6)
        │                │                  (native-RLP)   (in-circuit-RLP, private)
 storage_circuit.rs  rlp_circuit.rs       ← MPT-inclusion statement (§3.4 / §3.5)
        └──────┬─────────┘
          flock_bind.rs                   ← bind public values to the witness (§3.3)
          keccak_circuit.rs               ← Keccak-f, sponge, variable-length (§3.2)
          circuit.rs                      ← the only-ANDs boolean builder (§3.1)
              │
           Flock (BlockR1cs, prove_fast_core, Ligerito PCS)
```

### 3.1 `circuit.rs` — the only-ANDs boolean builder

Lowers a Boolean circuit to Flock's `BlockR1cs`. The encoding is dictated entirely
by `C = I`:

- **column 0 is a constant-1 wire** (`const_pin`), so we can use constants;
- a **committed wire** is either a free input or an AND-gate output;
- an **XOR / linear** value is *not* committed. It is carried **symbolically** as a
  `Lin = BTreeSet<usize>` — a set of committed columns XOR-ed together (column 0
  contributes a constant 1). `xor` is `symmetric_difference` (free — no gate);
  `and` allocates a gate whose A/B rows are the two operand column-sets.

```rust
let mut c = Circuit::new();
let a = c.input();                       // a free bit  {col}
let b = c.input();
let x = c.xor_many([&a, &b, &Circuit::one()]);  // a ⊕ b ⊕ 1, symbolic (no gate)
let g = c.and(&x, &b);                   // one AND gate; g = x·b
let low = c.build_min_m(22);             // lower to BlockR1cs (m ≥ 22 for Ligerito)
```

Two decisions here are load-bearing:

- **`commit(a)` = AND-with-1.** Keccak's linear layers (θ, χ's XORs) grow the `Lin`
  sets every round; chained across many `keccak_f` calls they blow up matrix rows
  (we measured a keccak-f prove at **54 s**). Re-committing each wire to a single
  column at round boundaries bounds that growth → **0.13 s**. Rule of thumb:
  *XOR is free, but linearize (`commit`) at layer boundaries.*
- **A single monotonic column counter** shared by inputs and gates (`Wire` enum).
  The naive scheme numbers inputs `1 + n_inputs` and gates `1 + n_inputs + gate_idx`
  — which only agree if all inputs precede all gates. Chaining Keccak sub-circuits
  *interleaves* them (node's inputs → node's gates → next node's inputs), and the
  two numbering schemes collided. One counter makes allocation order irrelevant.
  (This was the multi-node bug.)

### 3.2 `keccak_circuit.rs` — Keccak-256 in-circuit

- **`keccak_f`**: the 24-round permutation on 1600 state bits. **χ is the only
  nonlinear layer** — `a[x] = b[x] ⊕ b[x+2] ⊕ (b[x+1]·b[x+2])` — so exactly **one
  AND per state bit** (38 400 ANDs/perm). θ, ρ, π, ι are `F₂`-linear and live in
  the symbolic `Lin` sets (no gates). Each round ends with a `commit` of all 1600
  wires (see above). Validated bit-for-bit against `tiny_keccak::keccakf`.
- **`keccak256_full(c, msg_bits, n_bytes)`**: the sponge — absorb 136-byte blocks
  into the rate (lanes 0..16), permute, squeeze 256 bits. `n_bytes` is a
  compile-time constant. Validated vs the reference for 136/200/532-byte inputs.
- **`keccak256_var(c, msg_bits, len_bits, maxblocks)`**: the sponge for a message
  whose **length is a witness**, laid out in a fixed `maxblocks·136`-byte buffer.
  Every block is permuted (fixed R1CS shape) and its squeeze snapshotted; the
  `pad10*1` padding (`0x01` at byte `L`, `0x80` at the last byte of block
  `floor(L/136)`) is injected at the *witness* position `L` via a one-hot
  last-block selector; the digest is the snapshot after block `floor(L/136)`. This
  is what lets a node be hashed **without revealing its length** (§3.6, `flock_rlp`).
  Validated vs the reference for `L ∈ 1..543`, block boundaries included.

### 3.3 `flock_bind.rs` — binding public values (the glue)

Because `C = I` forbids `computed_digest == public_root` as a constraint, the
top-level equality must go through the PCS opening. We adopt the five techniques
from the (audited) `flock-xmss` glue, in the order they run:

1. **`prove_fast_core`** — run commit → zerocheck → lincheck and *stop before the
   opening*, yielding the base `ab`/`c` claims and the packed witness. One opening
   for everything.
2. **Ligerito backend** — succinct multilinear PCS (needs `m ≥ 22`,
   `log_batch_size = 6`).
3. **Fold the digest region to one scalar.** The 256-bit root digest occupies
   exactly **two aligned packed words** `G0, G1` (the circuit pads the digest to a
   256-bit boundary, `digest_word0 = width/128`). A `PackedDirectClaim` asserts
   `ẑ_packed(point) == value`; a Boolean `point` selects one word. Two words = two
   equalities.
4. **ρ-combine + a degree-2 sumcheck.** The two equalities `G_i == root_half_i`
   are combined with a random `ρ` into one claim `G0 + ρ(G1−G0) == rw0 + ρ·rw1`,
   discharged by a 1-round sumcheck whose single output binds to the witness via
   **one** `PackedDirectClaim`. (Schwartz–Zippel over `F₂¹²⁸` — the same idea as an
   RLC; see §5.) So the *pair* of word-openings collapses to a single opening.
5. **`absorb_statement`** — observe the public statement `(root, key, value)` into
   the Fiat–Shamir transcript *before* any challenge, so a different statement is a
   different transcript and can't be replayed.

The net effect: the whole proof — base R1CS *and* the "root digest == storage_root"
binding — is **one Ligerito opening**.

### 3.4 `storage_circuit.rs` — native-RLP MPT inclusion

This is the sound default. Only Keccak + the child linking are in-circuit; RLP
parsing and nibble routing are a **native walk over the node templates**.

- **`plan_hashed(templates, key)`** — walk the hashed nodes following the key's
  nibbles, deriving each on-path child offset **from the key nibble** (branch) and
  checking each extension's compact path against the key. Returns the offsets,
  depth, and whether the leaf is inlined.
- **`native_leaf(key, depth, trie_value)`** — reconstruct the leaf
  `rlp([compact(key[depth..], leaf), rlp(trie_value)])`. The leaf is a *pure
  function of the public statement*, so building it natively leaks nothing.
- **`build_inclusion(hashed, key, trie_value)`** — the Keccak chain: each node's
  on-path child slot is **wired directly to that child's in-circuit digest**
  (linking by construction); the deepest node's child is the leaf's hash (or the
  inlined leaf bytes). Only the **root** digest is exposed for the §3.3 binding.

**Why native routing is sound.** The root binding + collision resistance force
every hashed node's reconstruction to equal the *real* trie node. So the native
walk over the templates is a walk over the real trie — a wrong key-path, wrong
value, or wrong root all break either a nibble check or the hash chain. The
verifier **re-derives** `plan_hashed` from the (authenticated) templates and
trusts no prover-supplied offset. (See §6.)

### 3.5 `rlp_circuit.rs` — in-circuit RLP, the Flock-native way (no RLC)

Halo2 MPT circuits lean heavily on **Random Linear Combinations** to (a) form a
single Keccak-lookup key from a variable-length node and (b) compare fields at
data-dependent offsets. **Flock needs neither**, because:

1. **Keccak is built inline**, so a node's bytes already sit at *fixed bit
   positions* in the hashed message — there is no lookup key to form.
2. Routing is a **per-position mask**, not a dynamic-offset read: we compare a
   per-byte item index to the *public* key nibble.

And a Flock-specific simplification: because the Keccak chain already binds the
exact node bytes, the scan only has to **locate** the on-path child on real bytes,
never to *reject* malformed RLP.

The gadgets:

- **`scan_branch`** — a columnar left-to-right scan carrying, per byte, `rem`
  (payload bytes still owed by the current item) and `count` (items started so
  far). Transitions read only the current byte and the previous state → all
  **local**. One uniform rule handles every short-form item: *a starting item owes
  `bit7 ? (byte & 0x3f) : 0` payload bytes* — covering empty (`0x80`), 32-byte
  hash (`0xa0`), inlined string/list children (`0x8x`/`0xcx`), and single bytes.
  Item `i` is the bytes with `count == i+1`.
- **`on_path_child` / `wire_child_message`** — a per-position mask selects item
  `#nibble`; the child digest is placed there, each byte aligned by `31 − rem`
  (the child-hash byte index) through a 32-way MUX tree. **No data-dependent
  offset.** `wire_inlined_leaf_message` is the analog for an inlined leaf (pin the
  public leaf bytes, aligned by `(L−1) − rem`).
- **`parse_node_len`** — parse a node's total length in-circuit from its long-form
  list header (`0xf8`/`0xf9`), so the length is witness-derived and never carried.

### 3.6 The two end-to-end provers

**`flock_storage.rs` (native-RLP).** `prove_inclusion(root, key, trie_value,
hashed)` builds `build_inclusion`, runs `prove_bound` (§3.3), and packages the
proof with the templates (siblings zeroed). `verify_inclusion` re-derives
everything from the templates. Storage/account wrappers compute `key` and
`trie_value` and split the proof into hashed nodes + leaf via `n_hashed`.

**`flock_rlp.rs` (in-circuit-RLP, private, size-hidden).** `build_chain` builds
the same Keccak chain, but:
- each branch node's bytes are **private witness** in a fixed **`MAXNODE = 544`**
  (4-block) buffer; the on-path child is placed by `scan_branch` +
  `wire_child_message`; the node's length is `parse_node_len`'d and the node is
  hashed by **`keccak256_var`** — so the byte length is hidden and the R1CS shape
  is identical for a 67-byte and a 532-byte branch;
- **extension** nodes are built from **key-derived constants** + a wired child
  (their content is a public function of the key — nothing to hide — and pinning
  the key-derived compact path *is* the nibble check);
- the deepest node handles a hashed leaf (`keccak(native_leaf)` wired) or an
  **inlined leaf** (`native_leaf` pinned in place).
The verifier rebuilds the circuit from the public per-node **descriptors**
(`NodeDesc::{Branch, BranchLeaf, Ext}` — kinds + `payload_start` + extension
lengths), never the bytes.

---

## 4. How to use it

Proof inputs come from a JSON-RPC `eth_getProof` response (`proof::EthGetProof`).

**Native-RLP storage (public, cheapest):**

```rust
use flock_eth_proofs::flock_storage::{prove_storage, verify_storage};

// full_proof = the slot's proof nodes [root, …, leaf] as &[u8] slices
let proof = prove_storage(&storage_root, &slot, &value, &full_proof)?;
verify_storage(&proof, &storage_root, &slot, &value)?;   // Err on wrong root/value/slot
```

**Native-RLP account:**

```rust
use flock_eth_proofs::flock_storage::{prove_account, verify_account};
use flock_eth_proofs::account::Account;

let proof = prove_account(&state_root, &address, &account, &account_proof)?;
verify_account(&proof, &state_root, &address, &account)?;
```

**In-circuit-RLP storage (private node bytes, sizes hidden):**

```rust
use flock_eth_proofs::flock_rlp::{prove_storage_rlp, verify_storage_rlp};

// `hashed` = the branch/extension nodes (all but a separate leaf; or including the
// branch that inlines the leaf). The verifier never sees the node bytes.
let proof = prove_storage_rlp(&storage_root, &slot, &value, &hashed)?;
verify_storage_rlp(&proof, &storage_root, &slot, &value)?;
```

**Generic core (any `keccak`-keyed MPT), used by the wrappers:**

```rust
flock_storage::prove_inclusion(root, key, trie_value, hashed)   // native
flock_rlp::prove_inclusion_rlp(root, key, trie_value, hashed)   // in-circuit, private
```

The end-to-end runnable examples are the tests: `tests/flock_inclusion.rs` proves
the **real mainnet WETH** storage slot and account (both paths) plus synthetic
extension / inlined-leaf paths and the soundness negatives.

---

## 5. Architecture decisions & rationale

| Decision | Why (given Flock's constraints) |
|---|---|
| **Custom `BlockR1cs`, drive the generic prover** — not Flock's built-in hash walker | Keccak-f isn't exposed as reusable Flock matrices, and we need the MPT *linking* glue, which the walker doesn't do. |
| **only-ANDs encoding; XOR carried symbolically** | `C = I` forbids naked linear rows. χ is the sole nonlinear Keccak layer (1 AND/bit); θ/ρ/π/ι are linear → free `Lin` sets. |
| **`commit` (AND-with-1) at round boundaries** | Symbolic XOR sets grow every round and compound across chained Keccaks → matrix blow-up (54 s). Linearizing bounds it (0.13 s). |
| **Single monotonic column counter** | Chained sub-circuits interleave input/gate allocation; two separate numbering schemes collided columns. |
| **Link child→parent by construction** (wire the digest into the slot) | `C = I` forbids `slot == keccak(child)` as an assertion; defining the slot bytes *as* the child digest enforces it for free. |
| **Fold-to-scalar public binding via the PCS** | `C = I` forbids `digest == storage_root` as a row. The glue/`PackedDirectClaim` is the only route; folding 2 words → 1 opening keeps it cheap. |
| **Native RLP over authenticated templates** (`flock_storage`) | Sound *and* cheap: the hash chain forces templates = real nodes, so a native walk = a walk over the real trie. Verifier re-derives, trusts no offset. |
| **In-circuit RLP without RLC** (`flock_rlp`) | RLC exists to (a) key a Keccak *lookup* and (b) index dynamic offsets. Flock has no lookups (Keccak is inline) and uses masked selection, so neither is needed — a columnar scan + per-position mask replaces both. |
| **Variable-length Keccak in a fixed buffer** for size-hiding | Hiding a node's length means the R1CS shape can't depend on it; a fixed buffer + witness-length sponge is the only way (the real node hash must still be exact). |

The recurring theme: **`C = I` turns every "check `x == y`" into "define `x` from
`y`."** Inclusion is naturally constructive (wire the value in); the moment you
need a *negative* check (e.g. exclusion — "this slot is empty / this path
diverges"), you either pin a constant constructively or build an explicit forced
OR — which is exactly why exclusion is a separate, harder feature.

**On RLC vs. Flock's fold-to-scalar.** They are the same primitive — evaluate a
sequence-as-polynomial at a *post-commitment random point* to get a
collision-resistant one-field-element fingerprint (Schwartz–Zippel). Halo2 uses it
pervasively because its model (lookups + easy challenges) makes it the only cheap
way to move wide/variable data between tables. Flock uses it only at the binding
layer (`fold_prove`, `root_weights`) and *not* for RLP, because inline Keccak +
fixed byte positions remove the need.

---

## 6. Soundness

The single load-bearing fact is **collision resistance of Keccak-256 + the root
binding**:

1. The fold binds the in-circuit **root digest** to the public `storage_root`.
2. So `keccak(reconstructed_root) == storage_root` ⇒ (by CR) the reconstructed
   root equals the **real** root node.
3. Each node's on-path child slot is wired to `keccak(next node)`; matching the
   real node's slot forces (by CR) the next node = the real child. **Induction
   down the key's path.**
4. At the leaf, the deepest node's on-path slot equals `keccak(native_leaf)`,
   forcing the real leaf = `rlp([compact(key[depth..]), rlp(value)])` — i.e. the
   real trie maps `key` to `value`.
5. The nibble checks (offset = item `#key_nibble`; extension compact == key slice),
   whether native (`plan_hashed`, on authenticated templates) or in-circuit
   (`scan_branch` constraints), ensure the induction follows *the key's* path.

A cheating prover controls the witness/templates but must still hash to the fixed
`storage_root`; by CR that forces the real nodes, against which every check runs.
Wrong root/value/slot/account are all rejected (tested). Unsupported node shapes
are **rejected, never mis-accepted**.

---

## 7. Performance

Keccak dominates (each perm ≈ 38 400 ANDs; a 532-byte branch ≈ 4 perms). Indicative
(Apple silicon, `--release`):

- native-RLP real WETH storage (6 hashed nodes): **~8–10 s**;
- in-circuit-RLP, same slot, size-hidden (4 Keccak blocks/node): **~8–14 s**;
- `keccak_f` alone proves in ~0.1 s after the `commit` fix.

Correctness-first; the matrix Keccak is denser than Flock's tuned walker, which is
an acceptable trade for building the MPT glue ourselves.

---

## 8. Limitations & roadmap

Documented in `NEXT_STEPS.md`. Not soundness compromises:

- **Inclusion only.** Exclusion (prove a slot is 0 / absent) is out of scope for
  the circuits; native `mpt::verify_proof` handles it. Exclusion needs a terminal
  *refutation* (empty branch slot / divergent path / different leaf) — an explicit
  negative check, which under `C = I` is a constructive pin (empty slot) or a
  forced OR (divergence).
- **`flock_rlp` still leaks depth + node kinds** (byte *lengths* are hidden).
  Hiding depth needs padding the path to a fixed slot count with active/inactive
  MUXing — the remaining privacy step.
- **`MAXNODE` = 544 B is a fixed global** (every branch pays 4 Keccak blocks);
  extension nodes are public by nature (their bytes are a function of the key).
- **Long-form RLP prefixes** are handled where they occur (the node header, via
  `parse_node_len`); branch *children* are always ≤ 32 bytes → short form.

Module map: `circuit`/`keccak_circuit` (substrate), `rlp`/`nibbles`/`mpt`/`account`/
`proof` (native MPT + the byte-level spec), `flock_bind`/`storage_circuit`/
`rlp_circuit` (the in-circuit statement), `flock_storage`/`flock_rlp` (the provers),
`flock_mpt` (an earlier M3 variant that verifies the MPT natively and proves only
the path's Keccak-f permutations through Flock).
