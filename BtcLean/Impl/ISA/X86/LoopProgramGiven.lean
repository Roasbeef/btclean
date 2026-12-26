import BtcLean.Impl.ISA.LoopProgram
import BtcLean.Impl.ISA.LoopProgramArea
import BtcLean.Impl.ISA.LoopProgramRule
import BtcLean.Impl.ISA.X86.WitnessTurnDeep

/-!
  # A version-zero program and a witness of any size, in btcd's loop on x86-64

  The script of the program must not start with more than 1,000 items on its stack. If the
  program starts no script, then the witness can have any number of items.

  Checked claims:
  * These facts survive the run of a script, and the call of the loop.
  * A witness with at most 1,000 items has them.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.X86.WitnessTurn (Deep)

/-- The engine holds a version-zero program and its witness. The runtime calls get `f` bytes of the
stack, and `copy` bounds the heap for the items. -/
structure ProgramGiven (j : Job) (lib : Library) (w : Turn) (i : Nat) (prog : Word)
    (program : List UInt8) (wit : Word) (items : List Item) (room cap f copy : Nat) (m : Memory) :
    Prop where
  /-- The words of the engine, the program and the witness. -/
  held : ProgramHeld j w i prog program wit items room cap m
  /-- A script starts with at most 1,000 items on its stack. -/
  small : ∀ script stack, Starts program (sent items) script stack → stack.length ≤ 1000
  /-- What the loop needs if the items may not fit in the table of the main stack. -/
  deep : 1000 < items.length → Deep j lib w i prog program wit items room f copy m

variable {j : Job} {lib : Library} {w w' : Turn} {m heap : Memory} {prog wit : Word}
  {cost i room cap f copy need : Nat} {program : List UInt8} {items : List Item}

/-- A witness with at most 1,000 items. -/
theorem _root_.BtcLean.Impl.ISA.Loop.ProgramAt.given
    (A : ProgramAt j w i prog program wit items room cap m) :
    ProgramGiven j lib w i prog program wit items room cap f copy m where
  held := A.held
  small script stack starts := by
    have := starts.few
    have := A.input.few
    simp only [sent, List.length_reverse, List.length_map] at *
    omega
  deep many := absurd A.input.few (Nat.not_le.mpr many)

/-- The facts survive the run of a script. -/
theorem ProgramGiven.went (A : ProgramGiven j lib w i prog program wit items room cap f copy m)
    (h : Ready (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    ProgramGiven j lib w' i prog program wit items room cap f copy heap :=
  ⟨A.held.went h.toPrimed went, A.small, fun many => (A.deep many).went h went⟩

/-- They survive stores to the unused part of the stack. -/
theorem ProgramGiven.off (A : ProgramGiven j lib w i prog program wit items room 2 f copy m)
    (two : j.pl.count = 2) (h : Ready (j.under need) w m)
    (away : ∀ x, w.a.Off x → heap x = m x) :
    ProgramGiven j lib w i prog program wit items room 2 f copy heap :=
  ⟨A.held.off two h.toPrimed away, A.small, fun many => { A.deep many with
    input := (A.deep many).input.steady fun x mem =>
      ⟨mem, away x (h.frame.off x mem.1)⟩ }⟩

/-- If a program starts a script, then the witness has at most one more item than the stack. -/
theorem ProgramGiven.fits {script : List UInt8} {stack : List (List UInt8)}
    (A : ProgramGiven j lib w i prog program wit items room cap f copy m)
    (starts : Starts program (sent items) script stack) : items.length ≤ 1001 := by
  have small := A.small script stack starts
  have eq := starts.1
  have size : (sent items).length = items.length := by
    rw [sent, List.length_reverse, List.length_map]
  unfold opens at eq
  split at eq
  · split at eq
    · cases eq
    · split at eq
      · simp only [Option.some.injEq, Prod.mk.injEq] at eq
        rw [← eq.2, List.length_reverse, List.length_dropLast] at small
        omega
      · cases eq
  · split at eq
    · split at eq
      · omega
      · cases eq
    · cases eq

end BtcLean.Impl.ISA.X86.Loop
