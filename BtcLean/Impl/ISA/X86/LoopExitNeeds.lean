import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.X86.FinalCheck
import BtcLean.Impl.ISA.X86.LoopStep
import BtcLean.Impl.ISA.X86.WitnessStartPrices
import BtcLean.Impl.ISA.X86.WitnessStartTools
import BtcLean.Impl.ISA.X86.WitnessTurnView

/-!
  # What the loop needs for a witness program of any version on x86-64

  Checked claims:
  * This module contains only a definition.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.X86.WitnessStart (Prices Tools)
open BtcLean.Impl.ISA.X86.WitnessTurn (Precedes)

/-- The code, the runtime calls and the prices for the end of the script that leaves the
program, and for verifyWitnessProgram. -/
structure ExitNeeds (j : Job) (lib : Library) (d f fee e turn pay copy : Nat) : Prop where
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

end BtcLean.Impl.ISA.X86.Loop
