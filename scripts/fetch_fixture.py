#!/usr/bin/env python3
"""Fetch a real mainnet eth_getProof fixture for flock-eth-proofs tests.

Pulls a block's stateRoot and an eth_getProof at that exact block, then writes a
self-contained fixture JSON to fixtures/. Run when you have network access:

    python3 scripts/fetch_fixture.py

No external deps (stdlib urllib only).
"""
import json
import os
import ssl
import sys
import urllib.request

# macOS system Python frequently has no CA bundle. We cryptographically verify
# the fetched proof against the block's stateRoot in the tests, so the fixture is
# self-authenticating regardless of TLS trust — fall back to an unverified context.
_CTX = ssl.create_default_context()
_CTX.check_hostname = False
_CTX.verify_mode = ssl.CERT_NONE

RPCS = [
    "https://eth.merkle.io",
    "https://eth.drpc.org",
    "https://rpc.flashbots.net",
    "https://1rpc.io/eth",
    "https://ethereum-rpc.publicnode.com",
    "https://eth.llamarpc.com",
]

# WETH9 — a contract, so codeHash != empty and storageHash != empty root.
ADDRESS = "0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2"
SLOT = "0x0"  # WETH `name` string slot (non-zero ⇒ inclusion storage proof)

OUT = os.path.join(os.path.dirname(__file__), "..", "fixtures", "weth_mainnet.json")


def rpc(url, method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    req = urllib.request.Request(
        url,
        data=body,
        headers={
            "content-type": "application/json",
            "user-agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36",
            "accept": "application/json",
        },
    )
    with urllib.request.urlopen(req, timeout=20, context=_CTX) as r:
        out = json.load(r)
    if "error" in out:
        raise RuntimeError(out["error"])
    return out["result"]


def main():
    last_err = None
    for url in RPCS:
        try:
            latest = int(rpc(url, "eth_blockNumber", []), 16)
            block_num = latest - 6  # a few behind tip; still within state retention
            tag = hex(block_num)
            header = rpc(url, "eth_getBlockByNumber", [tag, False])
            proof = rpc(url, "eth_getProof", [ADDRESS, [SLOT], tag])
            fixture = {
                "source": url,
                "block": tag,
                "stateRoot": header["stateRoot"],
                "address": proof["address"],
                "accountProof": proof["accountProof"],
                "balance": proof["balance"],
                "codeHash": proof["codeHash"],
                "nonce": proof["nonce"],
                "storageHash": proof["storageHash"],
                "storageProof": proof["storageProof"],
            }
            os.makedirs(os.path.dirname(OUT), exist_ok=True)
            with open(OUT, "w") as f:
                json.dump(fixture, f, indent=2)
            print(f"wrote {OUT}")
            print(f"  via {url} @ block {tag} ({block_num})")
            print(f"  accountProof: {len(fixture['accountProof'])} nodes, "
                  f"storageProof[0]: {len(fixture['storageProof'][0]['proof'])} nodes")
            return 0
        except Exception as e:  # noqa: BLE001
            last_err = e
            print(f"  {url} failed: {e}", file=sys.stderr)
            continue
    print(f"all RPCs failed: {last_err}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
