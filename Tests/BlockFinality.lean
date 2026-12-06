import BtcLean.Consensus.BlockFinality
import Tests.GoldenVectors
import Tests.TransactionFixtures
/-!
  # Block finality

  Finite checks of `IsFinalTx` (`isFinalAt` below) and `blockFinalityRule`
  (`BtcLean/Consensus/BlockFinality.lean`). These are tests, not proofs:
  each `#guard` evaluates one case at build time.

  The `IsFinalTx` cases transcribe the absolute-lock part of Core v28.0's
  `CreateNewBlock_validity` test (`src/test/miner_tests.cpp:473-492`): a
  height lock of `tip + 1` and a time lock equal to the tip's median time
  past, both with sequence `MAX_SEQUENCE_NONFINAL`. Core runs them on a
  regtest chain built by the test; here the chain is 111 hand-built
  headers, heights 0 to 110, with times `1,600,000,000 + 600 * height`, so
  the tip's median time past is the time of height 105. Core's checks
  `CheckFinalTxAtTip` and `IsFinalTx` both call `IsFinalTx` at height
  `tip + 1` or `tip + 2` and a median time past, so each check is one
  evaluation of `isFinalAt`.

  The block cases are hand-built: the clock switching from the block's time
  to the median time past at the CSV height; a coinbase whose sequence is
  not `0xffffffff` and whose lock time therefore counts; a block whose time
  is not after the median time past, for which the bundle
  `TxBody.finalityRules` rejects a transaction Core accepts; and the mainnet
  genesis block and the coinbase of block 481,824 (from
  `Tests/GoldenVectors.lean`), both final at their heights.
-/

namespace Tests.BlockFinality

open BtcLean BtcLean.Consensus BtcLean.Serialize Tests.GoldenVectors Tests.TransactionFixtures

set_option linter.hashCommand false

/-! ## A hand-built chain -/

/-- The time of the hand-built header at `height`. -/
def timeAt (height : Nat) : Nat := 1_600_000_000 + 600 * height

/-- A header with the given time and every other field zero. -/
def header (time : Nat) : BlockHeader := ⟨1, 0, 0, UInt32.ofNat time, 0, 0⟩

/-- The previous headers of a block at `height`: heights `height - 1` down
to `0`, tip-first. -/
def chain (height : Nat) : List BlockHeader :=
  (List.range height).reverse.map fun h => header (timeAt h)

/-- The tip height in Core's test. -/
def tip : Nat := 110

/-- The median time past of the tip, the time of height 105. -/
def tipTime : Nat := medianTimePast (chain (tip + 1))

#guard tipTime == timeAt 105

/-- `CTxIn::MAX_SEQUENCE_NONFINAL`, `0xfffffffe`. -/
def maxSequenceNonfinal : UInt32 := 0xfffffffe

/-- A one-input transaction body with the given version, sequence and lock
time. -/
def body (sequence : UInt32) (lockTime : UInt32) (version : UInt32 := 1) : TxBody :=
  { version := version
    inputs := ⟨[{ ordinaryInput with sequence := sequence }], by simp⟩
    outputs := ⟨[ordinaryOutput], by decide⟩
    lockTime := lockTime }

/-- `IsFinalTx(tx, height, cutoff)`: the lock-time checker
`TxBody.isLockTimeSatisfied` in a context whose height is `height` and whose
selected time is `cutoff`. -/
def isFinalAt (b : TxBody) (height cutoff : Nat) : Bool :=
  b.isLockTimeSatisfied .medianTimePast ⟨height, cutoff, cutoff⟩

/-! ## `IsFinalTx` cases from `miner_tests.cpp` -/

-- Absolute height lock `tip + 1`: not final at `tip + 1`, final at `tip + 2`
-- (`miner_tests.cpp:476-481`).
#guard !isFinalAt (body maxSequenceNonfinal (UInt32.ofNat (tip + 1))) (tip + 1) tipTime
#guard isFinalAt (body maxSequenceNonfinal (UInt32.ofNat (tip + 1))) (tip + 2) tipTime

-- Absolute time lock equal to the tip's median time past: not final at that
-- cutoff, final one second later (`miner_tests.cpp:485-492`).
#guard !isFinalAt (body maxSequenceNonfinal (UInt32.ofNat tipTime)) (tip + 1) tipTime
#guard isFinalAt (body maxSequenceNonfinal (UInt32.ofNat tipTime)) (tip + 2) (tipTime + 1)

-- The same locks with sequence `0xffffffff` on the only input are final.
#guard isFinalAt (body 0xffffffff (UInt32.ofNat (tip + 1))) (tip + 1) tipTime
#guard isFinalAt (body 0xffffffff (UInt32.ofNat tipTime)) (tip + 1) tipTime

-- Lock time zero is final at height zero and cutoff zero.
#guard isFinalAt (body maxSequenceNonfinal 0) 0 0

-- The threshold: `499,999,999` is a height lock and `500,000,000` a time
-- lock.
#guard isFinalAt (body 0 499_999_999) 500_000_000 0
#guard !isFinalAt (body 0 499_999_999) 499_999_999 0xffffffff
#guard !isFinalAt (body 0 500_000_000) 0xffffffff 500_000_000
#guard isFinalAt (body 0 500_000_000) 0 500_000_001

/-! ## The block rule -/

/-- Mainnet parameters with the CSV height moved to `csv`, so a short
hand-built chain can cross it. -/
def params (csv : Nat) : ChainParams :=
  { ChainParams.mainnet with
    scriptFlags := { ScriptFlagParams.mainnet with checkSequenceVerifyHeight := csv } }

/-- A coinbase-shaped transaction with the given sequence and lock time. -/
def coinbase (sequence : UInt32) (lockTime : UInt32) : Tx :=
  .legacy
    { version := 1
      inputs := ⟨[{ coinbaseInput 4 with sequence := sequence }], by simp⟩
      outputs := ⟨[ordinaryOutput], by decide⟩
      lockTime := lockTime }
    (by simp)

/-- A block with the given time and transactions. -/
def block (time : Nat) (txs : List Tx) (bound : txs.length < 2 ^ 64 := by simp) : Block :=
  ⟨header time, ⟨txs, bound⟩⟩

/-- A transaction whose lock time is the tip's median time past. -/
def timeLocked : Tx := .legacy (body maxSequenceNonfinal (UInt32.ofNat tipTime)) (by simp [body])

/-- A block at `tip + 1`, timestamped one hour after the tip, holding a
final coinbase and `timeLocked`. -/
def timeLockedBlock : Block := block (timeAt tip + 3600) [coinbase 0xffffffff 0, timeLocked]

-- The coinbase is final and `Tx.Coinbase` classifies it as a coinbase.
#guard decide (coinbase 0xffffffff 0).Coinbase

-- Before the CSV height the cutoff is the block's time, which is after the
-- lock time, so the block passes; from the CSV height the cutoff is the
-- median time past, equal to the lock time, so it fails.
#guard lockTimeCutoff (params (tip + 2)) (tip + 1) (chain (tip + 1)) timeLockedBlock.header
  == timeAt tip + 3600
#guard lockTimeCutoff (params (tip + 1)) (tip + 1) (chain (tip + 1)) timeLockedBlock.header
  == tipTime
#guard (blockFinalityRule (params (tip + 2))).check (tip + 1, chain (tip + 1), timeLockedBlock)
#guard !(blockFinalityRule (params (tip + 1))).check (tip + 1, chain (tip + 1), timeLockedBlock)
#guard !(blockFinalityRule (params tip)).check (tip + 1, chain (tip + 1), timeLockedBlock)

-- At mainnet's CSV height, 419,328, the clock is the median time past.
#guard lockTimeClock ChainParams.mainnet 419_327 == .blockTime
#guard lockTimeClock ChainParams.mainnet 419_328 == .medianTimePast

/-! ## The coinbase -/

/-- A block at `tip + 1` holding only the given coinbase. -/
def coinbaseBlock (sequence : UInt32) (lockTime : UInt32) : Block :=
  block (timeAt tip + 3600) [coinbase sequence lockTime]

-- A coinbase with sequence `0xfffffffe` and lock time equal to the block's
-- height is not final; with lock time one below the height it is.
#guard !(blockFinalityRule (params 0)).check
  (tip + 1, chain (tip + 1), coinbaseBlock maxSequenceNonfinal (UInt32.ofNat (tip + 1)))
#guard (blockFinalityRule (params 0)).check
  (tip + 1, chain (tip + 1), coinbaseBlock maxSequenceNonfinal (UInt32.ofNat tip))
-- With sequence `0xffffffff` its lock time is ignored.
#guard (blockFinalityRule (params 0)).check
  (tip + 1, chain (tip + 1), coinbaseBlock 0xffffffff 0xfffffffe)
-- A coinbase time lock is compared with the median time past from the CSV
-- height on.
#guard !(blockFinalityRule (params 0)).check
  (tip + 1, chain (tip + 1), coinbaseBlock 0 (UInt32.ofNat tipTime))
#guard (blockFinalityRule (params 0)).check
  (tip + 1, chain (tip + 1), coinbaseBlock 0 (UInt32.ofNat (tipTime - 1)))

/-! ## The finality bundle when the header rule fails -/

/-- A transaction whose lock time is five seconds before the tip's median
time past. -/
def earlyTx : Tx := .legacy (body maxSequenceNonfinal (UInt32.ofNat (tipTime - 5))) (by simp [body])

/-- A block at `tip + 1` whose time is ten seconds before the tip's median
time past, so it fails `time-too-old`, holding `earlyTx`. -/
def earlyBlock : Block := block (tipTime - 10) [coinbase 0xffffffff 0, earlyTx]

/-- The header context of `earlyBlock` at `tip + 1`. -/
def earlyContext : HeaderContext := ⟨tip + 1, chain (tip + 1), earlyBlock.header⟩

#guard !HeaderContext.timeAfterMedianRule.check earlyContext
-- Core accepts the block's transactions: the lock time is before the median
-- time past.
#guard (blockFinalityRule (params 0)).check (tip + 1, chain (tip + 1), earlyBlock)
-- The bundle also requires the lock time to be before the block's time, and
-- rejects the second transaction.
#guard !(TxBody.finalityRules 0).check (earlyContext.txContext, earlyTx.body)

/-! ## Mainnet -/

-- The genesis block at height 0 with no previous headers.
#guard (blockFinalityRule ChainParams.mainnet).check (0, [], ChainParams.mainnetGenesis)

-- The coinbase of block 481,824 has lock time 0, so it is final at 481,824
-- whatever the cutoff.
#guard match hexBytes? segwitCoinbaseHex >>= fun bytes => Codec.decode (α := Tx) bytes with
  | some (tx, []) => tx.body.lockTime == 0 && isFinalAt tx.body 481_824 0
  | _ => false

end Tests.BlockFinality
