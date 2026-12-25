import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.X86.FinalCheck
import BtcLean.Impl.ISA.X86.LoopStep
import BtcLean.Impl.ISA.X86.WitnessStartPrices
import BtcLean.Impl.ISA.X86.WitnessStartTools
import BtcLean.Impl.ISA.X86.WitnessTurnView

/-!
  # What the loop needs for a version-zero witness program on x86-64

  Checked claims:
  * This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.X86.WitnessStart (Prices Tools)
open BtcLean.Impl.ISA.X86.WitnessTurn (Precedes)

/-- The code, the runtime calls and the prices for the end of the script that leaves the
program, for verifyWitnessProgram and for the witness script. -/
structure ProgramNeeds (j : Job) (lib : Library) (d k f fee e turn pay copy : Nat) : Prop where
  /-- The check of the last stack. -/
  check : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m
  /-- What verifyWitnessProgram calls. -/
  tools : ∀ I m, j.extra I m → Tools j.p lib j.H f fee e turn I m
  /-- Its heap. -/
  prices : Prices j.H pay copy
  /-- Its stack. -/
  deep : 232 + d ≤ j.need ∧ 744 + f ≤ j.need ∧ 392 + e ≤ j.need
  /-- The script that leaves the program is the output script. For a P2SH input it is the
  redeem script. -/
  place : ∃ mark, Precedes j.pl.index j.pl.count mark ∧
    ∀ I m, j.extra I m → readLE m (j.pl.vm + 82) 1 = mark
  /-- Every witness script is a script for the loop. -/
  steps : ∀ table text room script, table.toNat % 8 = 0 → script.length ≤ 10000 →
    StepNeeds (j.witness table text room script) lib k

/-- The heap for the witness script and for the steps around it. -/
def programBudget (j : Job) (pay copy : Nat) : Nat :=
  10000 * j.fee + 4 * j.H.charge 24 + WitnessStart.startCost j.H pay copy

end BtcLean.Impl.ISA.X86.Loop
