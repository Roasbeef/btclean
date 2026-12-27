import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Outputs
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Rule

/-!
  # The type `Chosen`

  This type belongs to `Start.lean`:
  the start of CheckWitnessMalleation of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The output `k` has the commitment of the block. -/
structure Chosen (tx : Tx) (k : Nat) : Prop where
  /-- The index is valid. -/
  lt : k < tx.body.outputs.val.length
  /-- It is the result of the search. -/
  scan : witnessCommitmentScan (-1) 0 tx.body.outputs.val = k
  /-- The output has a commitment. -/
  good : tx.body.outputs.val[k].isCoreWitnessCommitment = true

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
