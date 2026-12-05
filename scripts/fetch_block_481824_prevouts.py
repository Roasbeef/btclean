#!/usr/bin/env python3
"""Fetch the transactions that mainnet block 481824 spends from, and bundle them.

Reads the cached block (Tests/fixtures/block-<hash>.bin, fetched by `lake test`),
lists the txids its inputs name, and fetches each transaction's raw bytes from
several public esplora/mempool instances, slowly and resumably:

  * every authenticated response is cached as Tests/fixtures/txs/<txid>.bin,
    the cache `Tests/BlockScriptsFixture.lean` also uses, so a rerun skips it;
  * each source has its own worker and request pacing, and backs off on
    HTTP 429 (honoring Retry-After) and on errors;
  * a response is kept only if the double SHA-256 of its non-witness
    serialization equals the txid it was requested by.

Then it writes Tests/fixtures/block-481824-prevouts.bundle: a CompactSize
count followed by the raw transactions in order of first use by the block's
inputs. The Lean test decodes the bundle with the project's own codec and
re-checks every txid itself; this script's check is only a filter.

Usage: python3 scripts/fetch_block_481824_prevouts.py   (from the repo root)
"""
import hashlib
import os
import sys
import threading
import time
import urllib.error
import urllib.request

BLOCK = "0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893"
FIXTURES = os.path.join("Tests", "fixtures")
TXS = os.path.join(FIXTURES, "txs")
BUNDLE = os.path.join(FIXTURES, "block-481824-prevouts.bundle")
# (url template, seconds between requests on this source)
SOURCES = [
    ("https://blockstream.info/api/tx/{}/raw", 0.7),
    ("https://mempool.space/api/tx/{}/raw", 0.7),
    ("https://mempool.emzy.de/api/tx/{}/raw", 1.0),
    ("https://mempool.ninja/api/tx/{}/raw", 1.0),
]


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def compact(b, i):
    n = b[i]
    if n < 0xFD:
        return n, i + 1
    w = {0xFD: 2, 0xFE: 4, 0xFF: 8}[n]
    return int.from_bytes(b[i + 1:i + 1 + w], "little"), i + 1 + w


def parse_tx(b, i):
    """Return (input outpoints, end offset, non-witness serialization)."""
    start = i
    i += 4
    segwit = b[i] == 0 and b[i + 1] != 0
    if segwit:
        i += 2
    body_start = i
    n_in, i = compact(b, i)
    ins = []
    for _ in range(n_in):
        txid = b[i:i + 32]
        vout = int.from_bytes(b[i + 32:i + 36], "little")
        i += 36
        ln, i = compact(b, i)
        i += ln + 4
        ins.append((txid, vout))
    n_out, i = compact(b, i)
    for _ in range(n_out):
        i += 8
        ln, i = compact(b, i)
        i += ln
    body_end = i
    if segwit:
        for _ in range(n_in):
            n_items, i = compact(b, i)
            for _ in range(n_items):
                ln, i = compact(b, i)
                i += ln
    locktime = b[i:i + 4]
    i += 4
    stripped = b[start:start + 4] + b[body_start:body_end] + locktime
    return ins, i, stripped


def block_prevouts(block):
    """Txids (internal byte order) spent from, in order of first use."""
    i = 80
    n_tx, i = compact(block, i)
    txs = []
    for _ in range(n_tx):
        ins, i, stripped = parse_tx(block, i)
        txs.append((ins, sha256d(stripped)))
    own = {t[1] for t in txs}
    seen, order = set(), []
    for ins, _ in txs[1:]:
        for txid, _ in ins:
            if txid not in own and txid not in seen:
                seen.add(txid)
                order.append(txid)
    return order, sum(len(t[0]) for t in txs[1:])


def authentic(raw, txid):
    try:
        _, end, stripped = parse_tx(raw, 0)
    except Exception:
        return False
    return end == len(raw) and sha256d(stripped) == txid


def disp(txid):
    return txid[::-1].hex()


lock = threading.Lock()
queue = []
stats = {"ok": 0, "bad": 0, "429": 0, "err": 0}


def worker(template, gap):
    cool = 0.0
    while True:
        with lock:
            if not queue:
                return
            txid = queue.pop()
        name = disp(txid)
        done = False
        for _ in range(6):
            wait = max(0.0, cool - time.time())
            time.sleep(wait + gap)
            req = urllib.request.Request(
                template.format(name), headers={"User-Agent": "btclean-fixture/1"})
            try:
                raw = urllib.request.urlopen(req, timeout=30).read()
            except urllib.error.HTTPError as e:
                if e.code == 429:
                    ra = e.headers.get("Retry-After")
                    pause = float(ra) if ra and ra.isdigit() else 60.0
                    cool = time.time() + pause
                    stats["429"] += 1
                    print(f"{template.split('/')[2]}: 429, pausing {pause}s", flush=True)
                else:
                    stats["err"] += 1
                    cool = time.time() + 10
                    if e.code == 404:
                        break
                continue
            except Exception:
                stats["err"] += 1
                cool = time.time() + 10
                continue
            if authentic(raw, txid):
                try:
                    tmp = os.path.join(TXS, name + ".part")
                    with open(tmp, "wb") as f:
                        f.write(raw)
                    os.rename(tmp, os.path.join(TXS, name + ".bin"))
                except OSError as e:
                    # The machine may be out of file descriptors; retry later.
                    print(f"write failed: {e}", flush=True)
                    cool = time.time() + 20
                    continue
                stats["ok"] += 1
                done = True
                break
            stats["bad"] += 1
            break
        if not done:
            # Put it back for another source to try.
            with lock:
                queue.insert(0, txid)
            time.sleep(5)
        if stats["ok"] % 100 == 0 and done:
            print(f"fetched {stats['ok']} this run; {len(queue)} queued; {stats}", flush=True)


def main():
    path = os.path.join(FIXTURES, f"block-{BLOCK}.bin")
    block = open(path, "rb").read()
    order, n_inputs = block_prevouts(block)
    print(f"{n_inputs} inputs spend from {len(order)} distinct transactions", flush=True)
    os.makedirs(TXS, exist_ok=True)
    for f in os.listdir(TXS):
        if f.endswith(".part"):
            os.remove(os.path.join(TXS, f))
    queue.extend(t for t in reversed(order)
                 if not os.path.exists(os.path.join(TXS, disp(t) + ".bin")))
    print(f"{len(queue)} still to fetch", flush=True)
    threads = [threading.Thread(target=worker, args=s, daemon=True) for s in SOURCES]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    missing = [disp(t) for t in order if not os.path.exists(os.path.join(TXS, disp(t) + ".bin"))]
    if missing:
        print(f"{len(missing)} transactions still missing; rerun", flush=True)
        sys.exit(1)
    out = bytearray()
    n = len(order)
    out += bytes([n]) if n < 0xFD else b"\xfd" + n.to_bytes(2, "little")
    for t in order:
        out += open(os.path.join(TXS, disp(t) + ".bin"), "rb").read()
    open(BUNDLE, "wb").write(out)
    print(f"wrote {BUNDLE}: {len(out)} bytes, sha256 {hashlib.sha256(out).hexdigest()}")


if __name__ == "__main__":
    main()
