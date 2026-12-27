import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Outputs
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Rule

/-!
  # The type `Ends`

  This type belongs to `Start.lean`:
  the start of CheckWitnessMalleation of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The transactions of the block in registers. -/
structure Ends (p : Permissions) (a : Word) (tx : Tx) (xs : List Tx) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The start. -/
  u15 : u 15 = a
  /-- The end. -/
  u11 : u 11 = a + BitVec.ofNat 64 (16 * (tx :: xs).length)
  /-- The records fit. -/
  room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63
  /-- The records. -/
  rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
