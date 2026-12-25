import BtcLean.Impl.ISA.X86.LoopExitNeeds

/-!
  # What the loop needs for a version-zero witness program on x86-64

  Checked claims:
  * This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.ISA.Loop

/-- The code, the runtime calls and the prices for the end of the script that leaves the
program, for verifyWitnessProgram and for the witness script. -/
structure ProgramNeeds (j : Job) (lib : Library) (d k f fee e turn pay copy : Nat) : Prop extends
    ExitNeeds j lib d f fee e turn pay copy where
  /-- Every witness script is a script for the loop. -/
  steps : ∀ table text room script, table.toNat % 8 = 0 → script.length ≤ 10000 →
    StepNeeds (j.witness table text room script) lib k

/-- The heap for the witness script and for the steps around it. -/
def programBudget (j : Job) (pay copy : Nat) : Nat :=
  10000 * j.fee + 4 * j.H.charge 24 + WitnessStart.startCost j.H pay copy

end BtcLean.Impl.ISA.X86.Loop
