import BtcLean.Impl.ISA.LoopMoved
import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.RV64.FinalCheck
import BtcLean.Impl.ISA.RV64.LoopCrossNeeds
import BtcLean.Impl.ISA.RV64.LoopPressedStep

/-!
  # What a witness script with more than 1,000 items needs in btcd's loop on RV64

  These premises come on top of those for a witness with fewer items.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.Btcd.RiscV (Word)

/-- The loop for the witness script. The main stack is in the table `main` with `rows` rows. -/
abbrev movedJob (j : Job) (arr text : Word) (cap : Nat) (script : List UInt8) (main : Word)
    (rows : Nat) : Job := (j.witness arr text cap script).moved main rows

/-- The premises for a witness script on any table of the main stack. The runtime may use `d`
bytes of stack to move the table, and `rate` bytes pay for each item. -/
structure LongNeeds (j : Job) (lib : Library) (e depth fee d rate : Nat) : Prop extends
    CrossNeeds j lib e depth fee d rate where
  /-- The conversion of an error. -/
  error : ∀ I m, j.extra I m → Method.ErrorNeeds j.p lib j.H I m
  /-- The check of the final stack. -/
  check : ∀ (v : Visit) m main rows, j.extra v.I m → CheckCode (ground (j.moved main rows) v m) lib
  /-- Every witness script is a script for the loop. -/
  steps : ∀ arr text cap script main rows, arr.toNat % 8 = 0 → script.length ≤ 10000 →
    StepNeeds (movedJob j arr text cap script main rows) lib
  /-- executeOpcode serves every opcode that can add an item to a stack with too many items. -/
  presses : ∀ arr text cap script main rows,
    Pressing (movedJob j arr text cap script main rows) lib (j.fee + (2 * rows + 1) * rate)

end BtcLean.Impl.ISA.RV64.Loop
