import BtcLean.Impl.ISA.RV64.Chain.KeyOrder
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary

/-!
  # The type `Holds`

  This type belongs to `KeySet.lean`:
  A set of outpoints in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

/-- The bytes of the outpoint `k` are at `a`. -/
structure Holds (a : Word) (k : OutPoint) (m : Memory) : Prop where
  /-- The hash. -/
  txid : Spells a k.txid.bytes m
  /-- The number. -/
  vout : readLE m (a + 32#64) 4 = k.vout.toBitVec.setWidth 64

end BtcLean.Impl.ISA.RV64.Chain
