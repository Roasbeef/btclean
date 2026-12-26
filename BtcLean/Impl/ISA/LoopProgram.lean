import BtcLean.Impl.ISA.LoopProgramHeld
import BtcLean.Impl.ISA.LoopWitnessInput

/-!
  # A witness program in the state of btcd's loop

  While a script runs, the engine already holds the witness program, and the transaction
  holds the witness. This module does not depend on the architecture.

  Checked claims:
  * With at most 1,001 witness items, these facts also survive the run of a script.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)

/-- The engine holds a version-zero program for the input `i`, and the list of scripts
has space for one more. -/
structure ProgramAt (j : Job) (w : Turn) (i : Nat) (prog : Word) (program : List UInt8)
    (wit : Word) (items : List Item) (room cap : Nat) (m : Memory) : Prop where
  /-- The witness and the bytes of the program. -/
  input : WitnessInput j.p j.pl.vm i prog program wit items room w.I m
  /-- The fields of the engine. -/
  fields : Programs j.pl.vm prog program.length m
  /-- The list of scripts. -/
  free : Spare j w cap m

variable {j : Job} {w w' : Turn} {m heap : Memory} {cost i room cap need : Nat} {prog wit : Word}
  {program : List UInt8} {items : List Item}

/-- The facts without the bound for the number of items. -/
theorem ProgramAt.held (A : ProgramAt j w i prog program wit items room cap m) :
    ProgramHeld j w i prog program wit items room cap m :=
  ⟨A.input.toWitnessHeld, A.fields, A.free⟩

/-- The facts with the bound. -/
theorem ProgramHeld.at_most (A : ProgramHeld j w i prog program wit items room cap m)
    (few : items.length ≤ 1001) : ProgramAt j w i prog program wit items room cap m :=
  ⟨⟨A.input, few⟩, A.fields, A.free⟩

/-- The facts survive the run of a script. -/
theorem ProgramAt.went (A : ProgramAt j w i prog program wit items room cap m)
    (h : Primed (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    ProgramAt j w' i prog program wit items room cap heap :=
  (A.held.went h went).at_most A.input.few

end BtcLean.Impl.ISA.Loop
