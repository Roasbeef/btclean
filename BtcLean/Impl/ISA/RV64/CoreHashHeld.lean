import BtcLean.Impl.ISA.RV64.CoreHashFrame
import BtcLean.Impl.ISA.RV64.CoreLegacyJoin

/-!
  # The record `HashHeld`

  The linked constants of SignatureHash, which the caller holds outside the
  stack `S`.

  Checked claims: none. The module only states the type for `CoreLegacyDigest`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.WitnessHash (Foreign zone below)

set_option maxRecDepth 65536

/-- The linked constants of SignatureHash, which the caller holds outside
the stack `S`. -/
structure HashHeld (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) :
    Prop where
  /-- The multiplier for the input count is a caller range. -/
  thirteen : HeldRange p H S base coreRV64InverseThirteenBase 8
  /-- It is the inverse of thirteen. -/
  inputInverse : readLE base coreRV64InverseThirteenBase 8 = 5675921253449092805
  /-- The multiplier for the output count is a caller range. -/
  five : HeldRange p H S base coreRV64InverseFiveBase 8
  /-- It is the inverse of five. -/
  outputInverse : readLE base coreRV64InverseFiveBase 8 = 14757395258967641293
  /-- The table entry of the constant legacy digest is a caller range. -/
  oneSlot : HeldRange p H S base coreRV64LegacyOneSlotBase 8
  /-- The entry holds the address of the constant. -/
  oneEntry : readLE base coreRV64LegacyOneSlotBase 8 = coreRV64LegacyOneBase
  /-- The constant is mapped. -/
  one : Mapped coreRV64LegacyOneBase coreRV64LegacyOne base
  /-- It is a caller range. -/
  oneRange : HeldRange p H S base coreRV64LegacyOneBase 32

end BtcLean.Impl.ISA.RV64.CoreSpend
