import BtcLean.Impl.ISA.RV64.Chain.Reject
import BtcLean.Impl.ISA.RV64.Chain.RootKnown

/-!
  # The type `RootFault`

  This type belongs to `RootReject.lean`:
  the rejections of `CheckMerkleRoot` in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- The rejections. -/
inductive RootFault where
  /-- The root differs from the header. -/
  | differs
  /-- The list has equal pairs. -/
  | mutated

end BtcLean.Impl.ISA.RV64.Chain
