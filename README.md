# flock-eth-proofs

Prove **Ethereum state & storage proofs** with [Flock](../flock) — a
post-quantum, hash-based SNARK that is fastest when a computation is *dominated
by batched calls to one standard hash*.

Verifying an `eth_getProof` response is exactly that: a Merkle–Patricia path
where every parent→child edge is `keccak256(rlp(node)) == hash-in-parent`.
Keccak-256 is Flock's native circuit, and the parent→child links are Flock's
existing **Merkle-path glue**. So an Ethereum light-client / bridge that proves
state with Flock is **post-quantum** (it relies only on Keccak + Flock's
SHA-256 + proximity gaps), unlike today's pairing-based or Verkle approaches —
and notably Ethereum is itself moving *off* (quantum-vulnerable) Verkle toward a
binary hash tree, which is an even cleaner fit.

## Status

**Milestone 1 — native verifier (done).** A correct, well-tested reference
implementation of MPT account/storage proof verification — the *specification*
the Flock circuits must reproduce. Verified against a **real mainnet
`eth_getProof`** fixture (WETH, a 9-node account path + storage slot) in addition
to canonical RLP/Keccak vectors and `eth_trie` round-trips.

**Milestone 2 — Flock integration (done).** `flock-prover` is a path dependency;
`tests/flock_prove.rs` proves+verifies a batch of Keccak-f[1600] permutations
through Flock.

**Milestone 3 — Flock verifies a real proof (done).** `flock_mpt::flock_verify_account`
and `flock_verify_storage` verify an Ethereum **state**/**storage** proof while
*proving every Keccak-f permutation on the path through Flock*. `tests/flock_storage.rs`
runs this against the **real mainnet WETH fixture**: the account proof (9 nodes,
30 permutations proved) and storage proof (7 nodes, 24 permutations proved) both
verify, recovering values that match the live RPC.

```
cargo test --release        # native + real-fixture + Flock-verified state/storage proof
python3 scripts/fetch_fixture.py   # refresh the mainnet fixture (needs network)
```

### What Flock carries vs. what is still native

Flock proves the soundness-critical, expensive, post-quantum-relevant part — the
**Keccak-f permutations** of the actual node bytes — and that proof is verified.
The *linear* wiring (the sponge's absorb/pad/squeeze, the RLP framing, and the
parent→child / 17-ary branch routing) is currently checked natively. Moving that
wiring in-circuit as Flock glue `G` (so the whole statement is one succinct proof)
is the next milestone — see `mpt.rs`'s note on the `F`/`G` split.

## Architecture

```
eth_getProof JSON ──▶ proof.rs ──▶ bytes
                                     │
        ┌────────────────────────────┘
        ▼
   account.rs           keccak256(address) / keccak256(slot)
   (Account decode,  ──▶ mpt.rs (generic hexary MPT walk) ──▶ value | absent
    storage word)            │            │
                          rlp.rs      nibbles.rs
                       (RLP decode)  (hex-prefix path)
```

* `rlp.rs` — minimal hand-rolled RLP decoder (hand-rolled on purpose: the
  in-circuit verifier must reproduce these byte-level framing rules).
* `nibbles.rs` — hex-prefix (compact) path encoding for extension/leaf nodes.
* `mpt.rs` — the generic walk: index nodes by `keccak256`, follow parent→child
  hash links, return inclusion value or a proof of absence.
* `account.rs` — Ethereum account `[nonce, balance, storageRoot, codeHash]`
  and storage-word decoding on top of `mpt`.
* `proof.rs` — `eth_getProof` JSON model + hex helpers.

Correctness is anchored two ways: canonical RLP/Keccak known-answer vectors, and
end-to-end round-trips where the `eth_trie` crate builds the trie and emits real
proofs that our verifier (and `eth_trie`'s own verifier) must accept.

## How this maps onto Flock

| MPT verification step | Flock component |
|---|---|
| `keccak256(rlp(node))` for every node on the path | `F` — the batched Keccak-f[1600] circuit (already in Flock) |
| "child hash sits at offset X in the parent node" | `G` — Merkle-path glue (sparse linear, already in Flock) |
| which child slot to descend (the key nibble) | public direction selector (already in Merkle-path glue) |
| RLP framing / variable node type (branch/ext/leaf) | small new **linear** layout constraints per node type |
| `keccak256(address)` / `keccak256(slot)` key derivation | one extra Keccak instance per proof (folds into the batch) |

The only genuinely new glue vs. Flock's shipped Merkle-path argument is the
**RLP-framing-aware, node-type-specific linear layout** (branch = 17 items,
extension/leaf = 2 items + hex-prefix). It stays linear, so it fits Flock's `G`.

## Roadmap

* **M2** — express one node check as Flock's `F`+`G`; prove a single account
  path end-to-end against `flock-prover` (added as a path dependency).
* **M3** — batch many nodes / many proofs; benchmark proof size & prover time;
  compare to the Flock paper's Keccak throughput.
* **M4** — load real mainnet `eth_getProof` fixtures; storage multiproofs;
  target the post-Verkle binary-tree layout (EIP-7864) for the cleanest glue.

## License

Dual MIT / Apache-2.0, matching Flock.
