import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # The type `InvalidCopy`

  This type belongs to `StateInvalid.lean`:
  recording a rejection in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The two copies of the function. -/
inductive InvalidCopy where
  /-- The copy for blocks. -/
  | block
  /-- The copy for transactions. -/
  | tx

end BtcLean.Impl.ISA.RV64.Chain
