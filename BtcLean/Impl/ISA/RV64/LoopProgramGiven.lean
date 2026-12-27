import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.RV64.LoopProgramOpen
import BtcLean.Impl.ISA.RV64.LoopWidens

/-!
  # A version-zero program and a witness of any size in btcd's loop on RV64

  Checked claims:
  * These facts survive the run of a script and the call of the loop.
  * A witness with at most 1,001 items has them.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)

/-- The engine holds a version-zero program and its witness. For a long witness the loop has `more`
bytes of heap in addition. -/
structure ProgramGiven (j : Job) (lib : Library) (w : Turn) (i : Nat) (prog : Word)
    (program : List UInt8) (wit : Word) (items : List Item) (room cap e depth fee more : Nat)
    (m : Memory) : Prop where
  /-- The words of the engine, the program and the witness. -/
  held : ProgramHeld j w i prog program wit items room cap m
  /-- What the loop needs if the items may not fit in the table of the main stack. -/
  long : 1001 < items.length → ∃ d rate, LongWitness j lib w wit items e depth fee d rate m ∧
    longBudget j.fee rate items.length ≤ more

variable {j : Job} {lib : Library} {w w' : Turn} {m heap : Memory} {prog wit : Word}
  {cost i room cap need e depth fee more : Nat} {program : List UInt8} {items : List Item}

/-- A witness that fits in the table of the main stack. -/
theorem _root_.BtcLean.Impl.ISA.Loop.ProgramAt.given
    (A : ProgramAt j w i prog program wit items room cap m) :
    ProgramGiven j lib w i prog program wit items room cap e depth fee more m where
  held := A.held
  long many := absurd A.input.few (Nat.not_le.mpr many)

/-- The facts survive the run of a script. -/
theorem ProgramGiven.went
    (A : ProgramGiven j lib w i prog program wit items room cap e depth fee more m)
    (h : Primed (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    ProgramGiven j lib w' i prog program wit items room cap e depth fee more heap where
  held := A.held.went h went
  long many := by
    obtain ⟨d, rate, W, le⟩ := A.long many
    exact ⟨d, rate, W.went h went, le⟩

/-- They survive stores to the unused part of the stack. -/
theorem ProgramGiven.off
    (A : ProgramGiven j lib w i prog program wit items room 2 e depth fee more m)
    (two : j.pl.count = 2) (h : Primed (j.under need) w m)
    (away : ∀ x, w.a.Off x → heap x = m x) :
    ProgramGiven j lib w i prog program wit items room 2 e depth fee more heap where
  held := A.held.off two h away
  long many := by
    obtain ⟨d, rate, W, le⟩ := A.long many
    exact ⟨d, rate, W.off h away, le⟩

/-- The loop may write the header of the main stack for a long witness. -/
theorem ProgramGiven.widens
    (A : ProgramGiven j lib w i prog program wit items room cap e depth fee more m) :
    Widens j w (headWords j.pl items.length) :=
  widens_of fun many => by
    obtain ⟨_, _, W, _⟩ := A.long many
    exact W.freed

end BtcLean.Impl.ISA.RV64.Loop
