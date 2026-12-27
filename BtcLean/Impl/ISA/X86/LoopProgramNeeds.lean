import BtcLean.Impl.ISA.LoopMoved
import BtcLean.Impl.ISA.X86.LoopExitNeeds
import BtcLean.Impl.ISA.X86.LoopPressedStep
import BtcLean.Impl.ISA.X86.PayToHashSetTable

/-!
  # What the loop needs for a version-zero witness program on x86-64

  Checked claims:
  * This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.X86.PayToHash (RowPrice)

/-- The code, the runtime calls and the prices for the end of the script that leaves the
program, for verifyWitnessProgram and for the witness script. -/
structure ProgramNeeds (j : Job) (lib : Library) (d k f fee e turn pay copy : Nat) : Prop extends
    ExitNeeds j lib d f fee e turn pay copy where
  /-- Every witness script is a script for the loop. The table of the main stack can be a new
  one. -/
  steps : ∀ table text room script main rows, table.toNat % 8 = 0 → script.length ≤ 10000 →
    StepNeeds ((j.witness table text room script).moved main rows) lib k
  /-- If the runtime can move this table, then executeOpcode serves every opcode that can add an
  item to a stack with too many items. -/
  presses : ∀ rate, GrowsRows j.p lib j.H f → RowPrice j.H rate →
    ∀ table text room script main rows, Pressing ((j.witness table text room script).moved main
      rows) lib (j.fee + (2 * rows + 1) * rate)

/-- The heap for the witness script and for the steps around it. -/
def programBudget (j : Job) (pay copy : Nat) : Nat :=
  10000 * j.fee + 4 * j.H.charge 24 + WitnessStart.startCost j.H pay copy

end BtcLean.Impl.ISA.X86.Loop
