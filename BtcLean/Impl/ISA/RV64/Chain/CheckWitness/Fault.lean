import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Frame

/-!
  # The type `Fault`

  This type belongs to `Reject.lean`:
  the rejections of CheckWitnessMalleation of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The rejections. -/
inductive Fault where
  /-- A transaction has witness data, but the block has no commitment. -/
  | unexpected
  /-- The witness stack of the first input is not one item of 32 bytes. -/
  | nonce
  /-- The commitment differs from the hash. -/
  | mismatch

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
