import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Fault
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Frame

/-!
  # The type `FaultKnown`

  This type belongs to `Reject.lean`:
  the rejections of CheckWitnessMalleation of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The distance of the reason from the stack pointer of the caller. -/
abbrev Fault.reason : Fault → Word
  | .unexpected => 208#64
  | .nonce => 208#64
  | .mismatch => 240#64

/-- The distance of the message. -/
abbrev Fault.message : Fault → Word
  | .unexpected => 240#64
  | .nonce => 240#64
  | .mismatch => 272#64

/-- The ranges that the rejections may change. The saved registers are not among them. -/
abbrev lower (r : Nat → Word) : List (Word × Nat) := [(r 12, 72), (r 2 - 16688#64, 16616)]

/-- The state records the rejection and the strings of the function still exist. Register `i`
leads to the reason and register `j` to the message. -/
structure FaultKnown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (f : Fault) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 304#64
  /-- The two strings. -/
  slots : match f with
    | .mismatch => u 9 = r 2 - f.reason ∧ u 19 = r 2 - f.message ∧ u 8 = 0#64
    | _ => u 19 = r 2 - f.reason ∧ u 9 = r 2 - f.message
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps untouched u r
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The state and the strings. -/
  record : ∃ x y : Text, x.at_ = r 2 - f.reason ∧ y.at_ = r 2 - f.message ∧
    Recorded p H (lower r) (r 12) 5#64 7 [y, x] m heap

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
