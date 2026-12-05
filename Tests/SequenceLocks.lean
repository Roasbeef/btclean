import BtcLean.Consensus.SequenceLocks
import Tests.TransactionFixtures
/-!
  # BIP68 sequence locks

  Finite checks of `ancestorHeaders`, `sequenceLocks` and
  `sequenceLocksRule` (`BtcLean/Consensus/Ancestor.lean`,
  `BtcLean/Consensus/SequenceLocks.lean`). These are tests, not proofs:
  each `#guard` evaluates one case at build time.

  The cases transcribe the relative-lock part of Core v28.0's
  `CreateNewBlock_validity` test (`src/test/miner_tests.cpp:421-506`). Core
  runs them on a regtest chain built by the test; here the chain is 111
  hand-built headers, heights 0 to 110, with times `1,600,000,000 + 600 *
  height`. Core's direct `SequenceLocks` calls (lines 447 and 464) are
  transcribed as calls of `sequenceLocks`, including the block index of line
  447 at height `tip + 2` whose parent is the tip, which does not follow the
  height convention; height locks do not read the ancestors, so the result
  is the same as on a consistent chain, which is also checked.

  Core's `TestSequenceLocks` (lines 38-44) goes through the mempool's
  `CalculateLockPointsAtTip` and `CheckSequenceLocksAtTip`, which evaluate
  the same locks for a block at `tip + 1` on top of the tip; those checks
  are transcribed as `sequenceLocks` at `tip + 1`. The mempool and block
  template steps of the test (adding to the mempool, `CreateNewBlock` and
  the template's transaction count) are not consensus and are skipped. The
  median-time-past trick of lines 459-470, which adds 512 seconds to the
  last eleven headers, is transcribed by building that chain.

  The block rule is checked on a hand-built block whose coins come from
  `UtxoSet.blockSpentCoins?`, including a coin created earlier in the same
  block, which carries the block's height. Core's `txvalidation_tests.cpp`
  has no data-driven sequence-lock cases.
-/

namespace Tests.SequenceLocks

open BtcLean BtcLean.Consensus Tests.TransactionFixtures

set_option linter.hashCommand false

/-! ## A hand-built chain -/

/-- The time of the hand-built header at `height`. -/
def timeAt (height : Nat) : Nat := 1_600_000_000 + 600 * height

/-- A header with the given time and every other field zero. -/
def header (time : Nat) : BlockHeader := ⟨1, 0, 0, UInt32.ofNat time, 0, 0⟩

/-- The previous headers of a block at `height`, with `extra` seconds added
to the headers at heights `from` and above: heights `height - 1` down to
`0`, tip-first. -/
def chain (height : Nat) (extra : Nat := 0) (from_ : Nat := 0) : List BlockHeader :=
  (List.range height).reverse.map fun h =>
    header (timeAt h + if from_ ≤ h then extra else 0)

/-- The tip height in Core's test. -/
def tip : Nat := 110

/-- The tip's median time past, the time of height 105. -/
def tipTime : Nat := medianTimePast (chain (tip + 1))

#guard tipTime == timeAt 105

/-! ## Ancestors -/

-- The ancestor at `height - 1` is the parent; the ancestor at height `a`
-- heads a list of `a + 1` headers whose head has `a`'s time.
#guard ancestorHeaders (tip + 1) (chain (tip + 1)) tip == chain (tip + 1)
#guard (ancestorHeaders (tip + 1) (chain (tip + 1)) 7).length == 8
#guard ((ancestorHeaders (tip + 1) (chain (tip + 1)) 7).head?.map (·.time.toNat))
  == some (timeAt 7)
-- The median time past of the block at height 1 is the time of height 1
-- (two timestamps, index 1 of the sorted pair), and of genesis its own time.
#guard ancestorMedianTimePast (tip + 1) (chain (tip + 1)) 1 == timeAt 1
#guard ancestorMedianTimePast (tip + 1) (chain (tip + 1)) 0 == timeAt 0

/-! ## Transactions -/

/-- A one-input transaction body with the given version and sequence and
lock time zero. -/
def body (sequence : UInt32) (version : UInt32 := 2) : TxBody :=
  { version := version
    inputs := ⟨[{ ordinaryInput with sequence := sequence }], by simp⟩
    outputs := ⟨[ordinaryOutput], by decide⟩
    lockTime := 0 }

/-- `CTxIn::MAX_SEQUENCE_NONFINAL`, `0xfffffffe`. -/
def maxSequenceNonfinal : UInt32 := 0xfffffffe

/-! ## Relative height lock (`miner_tests.cpp:427-448`) -/

/-- The sequence `tip + 1`, a height lock of 111 blocks. -/
def heightLock : UInt32 := UInt32.ofNat (tip + 1)

-- The coin is at height 1. At `tip + 1` the lock pair's height is
-- `1 + 111 - 1 = 111`, not below 111, so the check fails.
#guard calculateSequenceLocks true (body heightLock) [1]
  (ancestorMedianTimePast (tip + 1) (chain (tip + 1))) == (111, -1)
#guard !sequenceLocks true (body heightLock) [1] (tip + 1) (chain (tip + 1))
-- Core's block index at `tip + 2` whose parent is the tip: the check passes.
#guard sequenceLocks true (body heightLock) [1] (tip + 2) (chain (tip + 1))
-- The same on the consistent chain of 112 headers.
#guard sequenceLocks true (body heightLock) [1] (tip + 2) (chain (tip + 2))

/-! ## Relative time lock (`miner_tests.cpp:450-470`) -/

/-- The sequence Core builds at line 452: the type flag and
`((tipTime + 1 - MTP(block 1)) >> 9) + 1`. -/
def timeLock : UInt32 :=
  UInt32.ofNat (0x400000 ||| (((tipTime + 1 - ancestorMedianTimePast (tip + 1)
    (chain (tip + 1)) 1) >>> 9) + 1))

#guard timeLock == 0x400000 ||| 122

-- The coin is at height 2, so the ancestor read is block 1. The lock pair's
-- time is `timeAt 1 + 122 * 512 - 1`, which is not below `tipTime`.
#guard calculateSequenceLocks true (body timeLock) [2]
  (ancestorMedianTimePast (tip + 1) (chain (tip + 1)))
  == (-1, ((timeAt 1 + 122 * 512 - 1 : Nat) : Int))
#guard !sequenceLocks true (body timeLock) [2] (tip + 1) (chain (tip + 1))
-- With 512 seconds added to the last eleven headers (heights 100 to 110),
-- the tip's median time past rises by 512 and block 1's does not change; the
-- check passes.
#guard medianTimePast (chain (tip + 1) 512 100) == tipTime + 512
#guard sequenceLocks true (body timeLock) [2] (tip + 1) (chain (tip + 1) 512 100)

/-! ## Absolute locks (`miner_tests.cpp:472-492`) -/

-- `MAX_SEQUENCE_NONFINAL` has the disable bit set, so there is no relative
-- lock, for coins at heights 3 and 4.
#guard sequenceLocks true (body maxSequenceNonfinal) [3] (tip + 1) (chain (tip + 1))
#guard sequenceLocks true (body maxSequenceNonfinal) [4] (tip + 1) (chain (tip + 1))

/-! ## A coin from the same block (`miner_tests.cpp:494-506`) -/

-- The coin is at `tip + 1`, the height of the block that spends it.
#guard sequenceLocks true (body 0) [tip + 1] (tip + 1) (chain (tip + 1))
#guard !sequenceLocks true (body 1) [tip + 1] (tip + 1) (chain (tip + 1))
#guard sequenceLocks true (body 0x400000) [tip + 1] (tip + 1) (chain (tip + 1))
#guard !sequenceLocks true (body (0x400000 ||| 1)) [tip + 1] (tip + 1) (chain (tip + 1))

/-! ## Enforcement -/

-- Without the flag, with version 1, or with the top version bit set (an
-- unsigned version of at least 2 in v28.0), the height lock behaves as the
-- definitions say.
#guard sequenceLocks false (body 1) [tip + 1] (tip + 1) (chain (tip + 1))
#guard sequenceLocks true (body 1 1) [tip + 1] (tip + 1) (chain (tip + 1))
#guard !sequenceLocks true (body 1 0x80000000) [tip + 1] (tip + 1) (chain (tip + 1))
-- The lock value is the low 16 bits: `0x10000` is a height lock of 0.
#guard sequenceLocks true (body 0x10000) [tip + 1] (tip + 1) (chain (tip + 1))
-- A height lock of `n` from a coin at height `c` passes exactly from height
-- `c + n`.
#guard !sequenceLocks true (body 10) [100] 109 (chain 109)
#guard sequenceLocks true (body 10) [100] 110 (chain 110)

/-! ## The block rule -/

/-- Mainnet parameters with the CSV height moved to `csv`. -/
def params (csv : Nat) : ChainParams :=
  { ChainParams.mainnet with
    scriptFlags := { ScriptFlagParams.mainnet with checkSequenceVerifyHeight := csv } }

/-- The outpoint of the coin the hand-built block spends first. -/
def fundingOutPoint : OutPoint := ⟨⟨List.replicate 32 0x11, by simp⟩, 0⟩

/-- The set holding one coin created at height 100 at `fundingOutPoint`. -/
def fundingUtxos : UtxoSet :=
  (∅ : UtxoSet).insert fundingOutPoint ⟨ordinaryOutput, ⟨100, false⟩⟩

/-- A version-2 transaction spending `outpoint` with the given sequence. -/
def spend (outpoint : OutPoint) (sequence : UInt32) : Tx :=
  .legacy
    { version := 2
      inputs := ⟨[{ ordinaryInput with prevout := outpoint, sequence := sequence }], by simp⟩
      outputs := ⟨[ordinaryOutput], by decide⟩
      lockTime := 0 }
    (by simp)

/-- A coinbase-shaped transaction. -/
def coinbase : Tx := coinbaseTx 4

/-- A block at `tip + 1` with a coinbase, a transaction spending the funding
coin with sequence `parentSequence`, and a transaction spending that
transaction's output with sequence `childSequence`. -/
def txs (parentSequence childSequence : UInt32) : List Tx :=
  let parent := spend fundingOutPoint parentSequence
  [coinbase, parent, spend ⟨parent.txid, 0⟩ childSequence]

/-- The block holding `txs parentSequence childSequence`. -/
def block (parentSequence childSequence : UInt32) : Block :=
  ⟨header (timeAt tip + 600), ⟨txs parentSequence childSequence, by simp [txs]⟩⟩

/-- The rule's verdict on the block at `tip + 1`, with the coins
`blockSpentCoins?` computes, or `none` when that computation fails. -/
def verdict (csv : Nat) (parentSequence childSequence : UInt32) : Option Bool :=
  (fundingUtxos.blockSpentCoins? (tip + 1) (txs parentSequence childSequence)).map
    fun spentCoins => (sequenceLocksRule (params csv)).check
      (tip + 1, chain (tip + 1), block parentSequence childSequence, spentCoins)

-- The child's coin carries the block's height, `tip + 1`.
#guard ((fundingUtxos.blockSpentCoins? (tip + 1) (txs 0 0)).map fun spentCoins =>
  spentCoins.map fun coins => coins.map (·.provenance.height)) == some [[], [100], [tip + 1]]
-- The parent's height lock of 11 from height 100 passes at 111; 12 fails.
#guard verdict 0 11 0 == some true
#guard verdict 0 12 0 == some false
-- The child's height lock of 1 from the same block fails; 0 passes.
#guard verdict 0 0 1 == some false
#guard verdict 0 0 0 == some true
-- Below the CSV height nothing is enforced.
#guard verdict (tip + 2) 12 1 == some true

/-- A version-2 coinbase-shaped transaction whose input's sequence is a
height lock of one block. -/
def lockedCoinbase : Tx :=
  .legacy
    { version := 2
      inputs := ⟨[{ coinbaseInput 4 with sequence := 1 }], by simp⟩
      outputs := ⟨[ordinaryOutput], by decide⟩
      lockTime := 0 }
    (by simp)

-- The coinbase is skipped: given a coin at the block's own height for its
-- input, it would fail if it were checked, but the rule does not check it.
#guard decide lockedCoinbase.Coinbase
#guard !sequenceLocks true lockedCoinbase.body [tip + 1] (tip + 1) (chain (tip + 1))
#guard (sequenceLocksRule (params 0)).check (tip + 1, chain (tip + 1),
  ⟨header (timeAt tip + 600), ⟨[lockedCoinbase], by simp⟩⟩,
  [[⟨ordinaryOutput, ⟨tip + 1, false⟩⟩]])
-- Coin lists that are not aligned with the transactions fail the rule.
#guard !(sequenceLocksRule (params (tip + 2))).check
  (tip + 1, chain (tip + 1), block 0 0, [[], []])

end Tests.SequenceLocks
