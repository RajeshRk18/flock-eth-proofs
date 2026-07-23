# DONE — no-compromise in-circuit MPT inclusion proof (storage + account)

**Achieved.** `flock_storage::prove_inclusion` / `verify_inclusion` (and the
`prove_storage`/`verify_storage`, `prove_account`/`verify_account` wrappers) prove
and verify a real Ethereum **storage or account (state) proof of arbitrary Merkle
depth** fully in-circuit through Flock, from a public statement
(`storage_root, slot, value` or `state_root, address, account`), with **no
under-constraint and no stubs**:

* **Value bound** — the leaf is reconstructed natively from `(key, depth, value)`
  and its digest (or its inline bytes) is pinned in-circuit; nothing is an opaque
  input (`storage_circuit::native_leaf`).
* **Key path bound** — every on-path child offset is derived from the *key nibble*
  (branch) and every extension's partial path is checked against the key
  (`storage_circuit::plan_hashed`); the verifier re-derives all of this from the
  public templates, trusting no prover-supplied offset.
* **Root bound** — only the root digest is folded to the public root
  (`flock_bind`, one Ligerito opening).

Soundness rests on collision resistance: the root binding forces every hashed node
to equal the *real* trie node, so the native nibble/leaf checks run against the
real trie. Handles branch, extension, hashed leaf, **inlined (<32-byte) leaf**, and
arbitrary depth. Verified end-to-end on the real mainnet WETH fixture (storage slot
+ account) and synthetic extension / inlined-leaf paths; wrong root / value / slot /
account are all rejected (`tests/flock_inclusion.rs`).

## Two prover paths

* **Native-RLP (`flock_storage`)** — the sound default. RLP parsing + nibble
  routing are a native walk over public, hash-authenticated templates; only Keccak
  + linking are in-circuit. Cheapest; the trie structure *and* node bytes are
  public (fine for public Ethereum proofs). Storage + account.
* **In-circuit-RLP (`flock_rlp`)** — the node bytes are **private witness**. An
  in-circuit columnar RLP scan ([`rlp_circuit`]) locates item `#nibble` and a
  mask-driven, `rem`-aligned wiring places the child there — no data-dependent
  offset, and **no RLC** (Flock builds Keccak inline, so bytes sit at fixed
  positions and routing is a per-position mask, not a lookup key). The verifier
  gets only the per-node structure (lengths / kinds), never the bytes, so sibling
  hashes / node contents stay hidden. Covers branches, extensions, hashed leaves,
  and inlined (<32-byte) leaves, at any depth. Validated end-to-end on the real
  mainnet WETH storage slot (6 branches, bytes private) + synthetic extension /
  inlined-leaf paths; wrong root / value / slot rejected.

### Size-hiding (`flock_rlp`)

Each scanned (branch) node is hashed in a **fixed `MAXNODE` = 544-byte buffer**
via **variable-length in-circuit Keccak** (`keccak_circuit::keccak256_var`), and
its byte length is **parsed in-circuit** from the list header
(`rlp_circuit::parse_node_len`) — so the length is a witness, never carried. The
R1CS shape is now identical for a 67-byte and a 532-byte branch; the descriptor
(`NodeDesc::Branch`) holds only `payload_start` (a 1-bit `0xf8`/`0xf9` header
class). Validated: `keccak256_var` matches the reference for lengths 1..543
(block boundaries included); the real WETH path (mixed 532/211-byte branches) and
all synthetic paths prove through the uniform buffer.

## Honest limitations (NOT soundness compromises)

* **Inclusion only.** Proving a slot is *absent* (exclusion) is out of scope; the
  native `mpt::verify_proof` still handles exclusion.
* **Depth + node *kinds* still public** in `flock_rlp` (byte *lengths* are now
  hidden). Hiding depth needs padding the path to a fixed max slot count with
  active/inactive MUXing — the remaining privacy step.
* **`MAXNODE` (544 B, 4 Keccak blocks) is a fixed global**, so every branch costs
  4 blocks (size-hiding's price); it covers storage branches (≤ 532 B). Extension
  nodes are public by nature (their bytes are a function of the key), so their
  size isn't hidden.
* **Long-form RLP prefixes**: handled where they occur — the node *header*
  (`0xf8`/`0xf9`) is parsed in-circuit. They never occur as branch *children*
  (≤ 32 bytes → short form).
* **Unsupported shapes are rejected, never mis-accepted.**

Foundational steps: 0 (only-ANDs circuit builder), 1 (keccak-f[1600]),
2 (keccak256 sponge), 3 (multi-block via per-round `commit`), 4 (`flock_bind`:
fold + ρ-sumcheck single-opening public binding). The N-node chain needed one
`Circuit` fix — a single monotonic column counter shared by inputs and gates, so
interleaved input/gate allocation across chained keccak sub-circuits can't collide
column numbers.

---

## Original plan (for reference)

Status: hashing engine done in-circuit (steps 0–2, committed & validated):
`circuit.rs` (only-ANDs builder), `keccak_circuit.rs` (`keccak_f`, `keccak256_one_block`).
Remaining: multi-block sponge, 2-node MPT linking, and **public binding** (the
irreducible piece — see below). This file is the turnkey recipe for a fresh session.

## Why public binding is mandatory (proved)

Under flock's `C = I` shape every committed wire is defined by exactly one row, so
there are **no naked linear constraints** — you cannot assert `computed_digest ==
public_root` inside the R1CS. The top-level `keccak256(root_node) == storage_root`
check therefore needs ≥1 `PackedDirectClaim` (evaluate committed `ẑ` at a point,
check `== public value`, folded into the PCS opening). No circuit construction
avoids this; it's a property of the constraint shape.

## Step 3 — multi-block sponge + 2-node linking (tractable, in the builder)

> **Step 3a DONE.** `keccak256_full` was never a logic bug — it was a resource
> blowup: the only-ANDs encoding carried XOR values symbolically, so `Lin` sets
> grew each round and compounded across chained `keccak_f` calls. Fixed by
> `Circuit::commit` (AND-with-1 to linearize) applied to the state after every
> keccak round, keeping rows sparse. keccak_f prove dropped 54s → 0.13s;
> multi-block validates 136/200/532-byte inputs vs the reference in 0.54s.

* **Multi-block keccak256**: generalize `keccak256_one_block` — split padded msg
  into 136-byte blocks; for block 0 absorb into a zero state; for block k≥1 XOR the
  block into the *rate lanes (0..16)* of the previous `keccak_f` output (capacity
  lanes 17..24 carry through), then `keccak_f`. Squeeze lanes 0..3. Validate vs
  `crate::keccak256` on a 532-byte input (a real branch node).
* **2-node storage path** (branch root → leaf), all *within one base block*:
  - leaf is fully determined by public `(slot, value)` ⇒ the verifier computes
    `leaf_hash = keccak256(leaf)` natively; it is **public**.
  - root_node bytes are witness EXCEPT the 32 bytes at the (public) branch-nibble
    offset, which are **pinned to `leaf_hash`** via input rows (empty/`{const}`),
    and the RLP framing bytes (public) likewise pinned. The other 15 child slots
    are free witness.
  - compute `digest_root = keccak256(root_node)` in-circuit (multi-block sponge).
  - the *only* thing left is `digest_root == storage_root` → step 4.

## Step 4 — public binding via PackedDirectClaim (the integration)

Do NOT use `prover::prove`. Mirror `flock-prover/src/r1cs_hashes/chain_common.rs`
(the verified template). Concrete calls (all confirmed to exist):

Prover:
1. `let core = prover::prove_fast_core(&r1cs, &pcs_params, z_packed, …, ch)`
   (`prover.rs:544`) — runs commit→zerocheck→lincheck, stops *before* the open;
   yields `ProveCore { ab, c, commitment, prover_data, z_packed, s_hat_v_* }`.
2. Build the public claim: `digest_root` occupies known committed columns in block
   0. Convert those columns → a packed point. Use `ring_switch::build_eq_sparse`
   (`ring_switch.rs:1662`) for `eq_ind`; `value = storage_root` folded the same way
   the chain folds public endpoints (`ChainFold::fold_public_phys`,
   `chain_common.rs:91`). Assemble a `pcs::PackedDirectClaim { point, value, eq_ind }`
   (`pcs.rs:117`). (256-bit digest = 2 packed words ⇒ 2 claims, or one region fold.)
3. `pcs::open_batch_mixed_with_precomputed_s_hat_v(prover_data, commitment,
   [ab, c], [packed_direct_claim], …, ch)` (`pcs.rs:273`) — one combined open.

Verifier:
1. `verifier::verify_core(&r1cs, &commitment, &proof, &lc, &pcs_params, ch)`
   (`verifier.rs:164`).
2. Rebuild the same `point` from public data; set `value = storage_root`;
   wrap as `pcs::PackedDirectClaimRef { point, value }` (`pcs.rs:784`).
3. `pcs::verify_opening_batch_mixed(…, [ab,c], [claim_ref], …, ch)` (`pcs.rs:791`).
   This adds `γ·value` to the target and checks `γ·eq_eval(point, challenges)`
   against the committed codeword ⇒ forces `ẑ(point) == storage_root`.

Bind `value` and `slot` the same way (or pin slot-derived bytes structurally as in
step 3). End-to-end test: build the 2-node circuit from the real WETH fixture's
storage path, prove, verify; assert recovered value == fixture value and that a
wrong `storage_root` makes verification fail.

## Reference points already mapped

`BlockR1cs` fields all `pub`; build matrices directly. `prove`/`verify` generic
path confirmed working from this crate (`tests/flock_custom_r1cs.rs`). The
chain/merkle modules are the literal copy-targets for the mixed-open. Keccak as
only-ANDs is dense (validated keccak-f prove took ~54s at m=19); for a 2-node proof
expect minutes — fine for correctness, optimize later (or reuse `KeccakSetup`'s
walker keccak + glue if perf matters).
