#!/usr/bin/env python3
"""Check testnet3's coinbases below the BIP34 height against local block files.

Reads a Bitcoin Core testnet3 block directory (the raw blkNNNNN.dat files),
read-only, and reports on the chain from the genesis block to the block at
the BIP34 height, 21,111. The chain is selected by an anchor, not by
guessing: Bitcoin Core v28.0's testnet3 `BIP34Hash`
(`kernel/chainparams.cpp:217`), the hash of block 21,111, which the tree
states as `ChainParams.testnet3Bip34Hash` (`Consensus/Networks/Testnet3.lean`).
The script walks back by previous-block hash from the anchor and checks that
the walk ends at Core's asserted testnet3 genesis hash after 21,111 steps.

For every block on that path it checks that the double SHA-256 of the
80-byte header is the hash the path names, that each header's previous-block
field is the hash of the block below, and that the merkle root of the
block's txids equals the header's merkle root field, so each coinbase txid
is committed to by an anchored header.

Over the coinbases of heights 1 to 21,110 (the blocks below the BIP34 height
other than the genesis block, whose output Core never adds to the coin set)
it reports three facts, the testnet3 counterparts of the mainnet data facts
in `Consensus/PreBip34CoinbaseRepeats.lean`:

  * repeats: every pair of heights whose coinbases have the same txid
    (`PreBip34RepeatPairs`), and for each pair whether the earlier
    coinbase's outputs were all spent before the later block (the BIP30
    condition) and which were not;
  * indications: every coinbase whose scriptSig begins with the minimal push
    of a height from 21,111 up to 1,983,702 (`PreBip34Indications`);
  * the genesis coinbase txid, for reference.

Usage: python3 -I scripts/testnet3_pre_bip34_coinbases.py <testnet3 datadir>
where the datadir holds blocks/blk00000.dat and so on. Standard library only.
The script opens the block files for reading and writes nothing.
"""
import hashlib
import os
import sys

MAGIC = bytes.fromhex("0b110907")
# Core v28.0 testnet3 hashGenesisBlock (chainparams.cpp:256), display order.
GENESIS = "000000000933ea01ad0ee984209779baaec3ced90fa3f408719526f8d77f4943"
# Core v28.0 testnet3 BIP34Hash (chainparams.cpp:217), display order.
BIP34_HASH = "0000000023b3a96d3484e5abb3755c413e7d41500f8e2a5c3f0dd01299cd8ef8"
BIP34_HEIGHT = 21111
# BIP34_IMPLIES_BIP30_LIMIT (validation.cpp:2533), the same on every network.
BIP30_LIMIT = 1983702


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def display(h):
    return h[::-1].hex()


def compact(b, i):
    n = b[i]
    if n < 0xFD:
        return n, i + 1
    if n == 0xFD:
        return int.from_bytes(b[i + 1:i + 3], "little"), i + 3
    if n == 0xFE:
        return int.from_bytes(b[i + 1:i + 5], "little"), i + 5
    return int.from_bytes(b[i + 1:i + 9], "little"), i + 9


def parse_tx(b, i):
    """Parse one transaction at offset i. Returns (txid, inputs, outputs, end)
    where inputs is a list of (prev txid, prev vout, scriptSig) and outputs a
    list of (value, scriptPubKey)."""
    start = i
    version = b[i:i + 4]
    i += 4
    segwit = b[i] == 0 and b[i + 1] == 1
    if segwit:
        i += 2
    body_start = i
    nin, i = compact(b, i)
    inputs = []
    for _ in range(nin):
        prev = b[i:i + 32]
        vout = int.from_bytes(b[i + 32:i + 36], "little")
        i += 36
        slen, i = compact(b, i)
        inputs.append((prev, vout, b[i:i + slen]))
        i += slen + 4
    nout, i = compact(b, i)
    outputs = []
    for _ in range(nout):
        value = int.from_bytes(b[i:i + 8], "little")
        i += 8
        slen, i = compact(b, i)
        outputs.append((value, b[i:i + slen]))
        i += slen
    body_end = i
    if segwit:
        for _ in range(nin):
            items, i = compact(b, i)
            for _ in range(items):
                ilen, i = compact(b, i)
                i += ilen
    locktime = b[i:i + 4]
    i += 4
    if segwit:
        stripped = version + b[body_start:body_end] + locktime
    else:
        stripped = b[start:i]
    return sha256d(stripped), inputs, outputs, i


def parse_block(b):
    ntx, i = compact(b, 80)
    txs = []
    for _ in range(ntx):
        txid, inputs, outputs, i = parse_tx(b, i)
        txs.append((txid, inputs, outputs))
    if i != len(b):
        raise ValueError("trailing bytes after the last transaction")
    return txs


def merkle_root(txids):
    level = list(txids)
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [sha256d(level[k] + level[k + 1]) for k in range(0, len(level), 2)]
    return level[0]


def script_num_push(n):
    """The minimal push of a non-negative integer, as `CScript() << n`
    serializes it (the tree's `coinbaseHeightPrefix`) for n > 16."""
    data = []
    while n:
        data.append(n & 0xFF)
        n >>= 8
    if data[-1] & 0x80:
        data.append(0)
    return bytes([len(data)]) + bytes(data)


def indicated_height(script_sig):
    """The height in [BIP34_HEIGHT, BIP30_LIMIT) whose push begins
    script_sig, or None. Every such height is pushed as 2 or 3 data
    bytes."""
    if not script_sig or not 1 <= script_sig[0] <= 4:
        return None
    n = script_sig[0]
    data = script_sig[1:1 + n]
    if len(data) != n or data[-1] & 0x80:
        return None
    value = int.from_bytes(data, "little")
    if BIP34_HEIGHT <= value < BIP30_LIMIT and script_num_push(value) == script_sig[:1 + n]:
        return value
    return None


def scan(blocks_dir):
    """Index headers file by file until the anchor's ancestry reaches the
    genesis block. Returns (index, path) with index mapping a header hash to
    (file, offset, length, previous hash) and path the hashes from height 0
    to the anchor."""
    index = {}
    genesis = bytes.fromhex(GENESIS)[::-1]
    anchor = bytes.fromhex(BIP34_HASH)[::-1]
    names = sorted(n for n in os.listdir(blocks_dir)
                   if n.startswith("blk") and n.endswith(".dat"))
    for name in names:
        path = os.path.join(blocks_dir, name)
        with open(path, "rb") as f:
            data = f.read()
        i = 0
        while i + 8 <= len(data):
            if data[i:i + 4] != MAGIC:
                # Core preallocates block files with zeros; the rest is padding.
                break
            length = int.from_bytes(data[i + 4:i + 8], "little")
            header = data[i + 8:i + 88]
            h = sha256d(header)
            index.setdefault(h, (path, i + 8, length, header[4:36]))
            i += 8 + length
        if anchor in index:
            chain = [anchor]
            while chain[-1] in index and chain[-1] != genesis:
                chain.append(index[chain[-1]][3])
            if chain[-1] == genesis and genesis in index:
                chain.reverse()
                return index, chain, name
    sys.exit("the anchor's ancestry does not reach the genesis block in these files")


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    blocks_dir = os.path.join(sys.argv[1], "blocks")
    index, chain, last_file = scan(blocks_dir)
    if len(chain) != BIP34_HEIGHT + 1:
        sys.exit("the anchor is at height %d, not %d" % (len(chain) - 1, BIP34_HEIGHT))

    coinbases = []      # height -> (txid, scriptSig, outputs)
    spends = {}         # (txid, vout) -> list of spending heights
    handles = {}
    for height, h in enumerate(chain):
        path, offset, length, prev = index[h]
        if path not in handles:
            handles[path] = open(path, "rb")
        f = handles[path]
        f.seek(offset)
        raw = f.read(length)
        if sha256d(raw[:80]) != h:
            sys.exit("header hash mismatch at height %d" % height)
        if height > 0 and prev != chain[height - 1]:
            sys.exit("previous-hash mismatch at height %d" % height)
        txs = parse_block(raw)
        if merkle_root([t[0] for t in txs]) != raw[36:68]:
            sys.exit("merkle root mismatch at height %d" % height)
        cb_txid, cb_inputs, cb_outputs = txs[0]
        coinbases.append((cb_txid, cb_inputs[0][2], cb_outputs))
        for txid, inputs, _ in txs[1:]:
            for prev_txid, vout, _ in inputs:
                spends.setdefault((prev_txid, vout), []).append(height)
    for f in handles.values():
        f.close()

    print("anchor (Core v28.0 testnet3 BIP34Hash): %s" % BIP34_HASH)
    print("genesis (Core v28.0 testnet3 hashGenesisBlock): %s" % GENESIS)
    print("block files read: blk00000.dat through %s" % last_file)
    print("blocks on the anchored path: %d (heights 0 to %d)" % (len(chain), len(chain) - 1))
    print("checked on every block of the path: header double SHA-256, previous-hash link, "
          "merkle root of the txids")
    print("genesis coinbase txid: %s" % display(coinbases[0][0]))

    first = {}
    repeats = []
    for height in range(1, BIP34_HEIGHT):
        txid = coinbases[height][0]
        if txid in first:
            repeats.append((first[txid], height))
        else:
            first[txid] = height
    print("coinbases examined: heights 1 to %d (%d)" % (BIP34_HEIGHT - 1, BIP34_HEIGHT - 1))
    print("distinct coinbase txids: %d" % len(first))
    print("repeated coinbase pairs: %d" % len(repeats))
    for earlier, later in repeats:
        txid = coinbases[earlier][0]
        unspent = [v for v in range(len(coinbases[earlier][2]))
                   if not any(earlier < s < later for s in spends.get((txid, v), []))]
        print("  repeat %d/%d txid %s outputs %d unspent before %d: %s"
              % (earlier, later, display(txid), len(coinbases[earlier][2]), later,
                 unspent if unspent else "none (BIP30 condition holds)"))

    indications = []
    for height in range(1, BIP34_HEIGHT):
        v = indicated_height(coinbases[height][1])
        if v is not None:
            indications.append((height, v))
    print("coinbases indicating a height in [%d, %d): %d" % (BIP34_HEIGHT, BIP30_LIMIT,
                                                               len(indications)))
    for height, v in indications:
        print("  indication %d -> %d scriptSig %s" % (height, v, coinbases[height][1].hex()))


if __name__ == "__main__":
    main()
