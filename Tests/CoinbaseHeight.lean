import BtcLean
import Tests.GoldenVectors
/-!
  # The BIP34 coinbase height prefix

  Checks `coinbaseHeightPrefix` and `coinbaseHeightRule` against two records.

  The first is a hand-built table: for each height, the bytes of
  `CScript() << nHeight` as computed by a separate Python transcription of
  `CScript::push_int64` and `CScriptNum::serialize` (Bitcoin Core v28.0,
  `src/script/script.h:348-379, 416-431`). The heights cover each branch of
  `push_int64` (0, 1, 16 and 17), each Script number length up to 4 bytes,
  the sign-byte boundaries 127/128 and 32767/32768, `2 ^ 23` (the least
  height with a 5-byte prefix) and `2 ^ 31 - 1`, the mainnet heights 227,930
  (the last height before BIP34) and 227,931 (the first height under it), and
  481,824.

  The second is mainnet: the coinbase of block 481,824, the standalone vector
  `segwitCoinbaseHex` in `Tests/GoldenVectors.lean`, which the `lake test`
  fixture checks is byte-identical to the coinbase of the real block. Its
  scriptSig begins `03 20 5a 07`, and the rule accepts it at 481,824 and
  rejects it at the neighbouring heights. The coinbases of mainnet blocks
  227,930 and 227,931 are not in the tree, so the activation boundary is
  tested only on hand-built blocks.
-/

namespace Tests.CoinbaseHeight

open BtcLean BtcLean.Consensus BtcLean.Serialize Tests.GoldenVectors

set_option linter.hashCommand false

/-- `(height, CScript() << height)` from the Python transcription. -/
def prefixRows : List (Nat × List UInt8) :=
  [(0, [0x00]),
    (1, [0x51]),
    (16, [0x60]),
    (17, [0x01, 0x11]),
    (127, [0x01, 0x7f]),
    (128, [0x02, 0x80, 0x00]),
    (255, [0x02, 0xff, 0x00]),
    (256, [0x02, 0x00, 0x01]),
    (32767, [0x02, 0xff, 0x7f]),
    (32768, [0x03, 0x00, 0x80, 0x00]),
    (227930, [0x03, 0x5a, 0x7a, 0x03]),
    (227931, [0x03, 0x5b, 0x7a, 0x03]),
    (481824, [0x03, 0x20, 0x5a, 0x07]),
    (8388608, [0x04, 0x00, 0x00, 0x80, 0x00]),
    (2147483647, [0x04, 0xff, 0xff, 0xff, 0x7f])]

#guard prefixRows.all fun (height, bytes) => coinbaseHeightPrefix height == bytes

-- `2 ^ 23` attains the 5-byte bound of `coinbaseHeightPrefix_length_le`.
#guard (coinbaseHeightPrefix (2 ^ 23)).length == 5

-- The other `push_int64` branches: `OP_1NEGATE`, a negative Script number,
-- and the largest `int64_t`, which attains the 9-byte bound.
#guard pushInt64 (-1) == [0x4f]
#guard pushInt64 (-2) == [0x01, 0x82]
#guard pushInt64 (2 ^ 63 - 1) == [0x08, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f]

/-- A block with the mainnet genesis header and the given transactions. The
coinbase height rule reads only the transactions. -/
def blockWith (txs : List Tx) (h : txs.length < 2 ^ 64 := by decide) : Block :=
  { header := ChainParams.mainnet.genesis.header, txs := ⟨txs, h⟩ }

/-- A legacy coinbase whose one input has the given scriptSig. -/
def coinbaseWith (scriptSig : List UInt8) (h : scriptSig.length < 2 ^ 64 := by decide) : Tx :=
  .legacy
    { version := 1
      inputs := ⟨[{ prevout := OutPoint.null, scriptSig := ⟨⟨scriptSig, h⟩⟩, sequence := 0 }],
        by simp⟩
      outputs := ⟨[], by decide⟩
      lockTime := 0 }
    (by simp)

/-- The mainnet coinbase height rule's verdict at `height` on a block. -/
def verdict (height : Nat) (b : Block) : Bool :=
  (coinbaseHeightRule ChainParams.mainnet).check (height, b)

-- Block 481,824's coinbase: its scriptSig begins `03 20 5a 07`, and the rule
-- accepts it at 481,824 and nowhere next to it.
#guard match hexBytes? segwitCoinbaseHex >>= Codec.decode (α := Tx) with
  | some (coinbase, []) =>
    let b := blockWith [coinbase] (by simp)
    b.firstScriptSig.take 4 == [0x03, 0x20, 0x5a, 0x07]
    && verdict 481824 b
    && !verdict 481823 b
    && !verdict 481825 b
  | _ => false

-- The activation boundary on hand-built coinbases: at 227,930 any scriptSig
-- passes; at 227,931 only one beginning with that height's prefix does.
#guard verdict 227930 (blockWith [coinbaseWith [0x51, 0x51]])
#guard !verdict 227931 (blockWith [coinbaseWith [0x51, 0x51]])
#guard verdict 227931 (blockWith [coinbaseWith [0x03, 0x5b, 0x7a, 0x03]])
#guard verdict 227931 (blockWith [coinbaseWith [0x03, 0x5b, 0x7a, 0x03, 0xde, 0xad]])
#guard !verdict 227931 (blockWith [coinbaseWith [0x03, 0x5b, 0x7a]])
#guard !verdict 227931 (blockWith [coinbaseWith [0x03, 0x5a, 0x7a, 0x03]])

-- A block without a transaction passes before BIP34 and fails from it.
#guard verdict 0 (blockWith [])
#guard !verdict 227931 (blockWith [])

-- The genesis block passes at height 0, where the rule is not yet active.
#guard verdict 0 ChainParams.mainnet.genesis

end Tests.CoinbaseHeight
