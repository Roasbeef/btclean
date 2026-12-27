import BtcLean.Impl.ISA.LoopProgramArea
import BtcLean.Impl.ISA.LoopProgramHeld
import BtcLean.Impl.ISA.RV64.LoopFreedKept
import BtcLean.Impl.ISA.RV64.LoopLongNeeds

/-!
  # A long witness for a version-zero program in btcd's loop on RV64

  verifyWitnessProgram may take another table for the main stack, so the witness may not contain
  the header of the stack.

  Checked claims:
  * These facts survive the run of a script and the call of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)

/-- What the loop needs if the items of the witness may not fit in the table of the main stack. -/
structure LongWitness (j : Job) (lib : Library) (w : Turn) (wit : Word) (items : List Item)
    (e depth fee d rate : Nat) (m : Memory) : Prop where
  /-- The code and the runtime. -/
  needs : LongNeeds j lib e depth fee d rate
  /-- The witness does not contain the header of the stack. -/
  witness : Witnessed j.p (headless j.pl.vm w.I) m wit items
  /-- btcd reads at most 4,000,000 items from the network. -/
  thin : items.length < 2 ^ 28
  /-- The other premises do not depend on this header. -/
  freed : Freed j w

/-- The additional heap for a long witness with `size` items: for its script, for the tables of the
main stack, and for the first opcode. -/
def longBudget (fee rate size : Nat) : Nat :=
  (4 * size + 1) * rate + (fee + (4 * size + 2007) * rate)

variable {j : Job} {lib : Library} {w w' : Turn} {m heap : Memory} {wit : Word}
  {cost need e depth fee d rate : Nat} {items : List Item}

namespace LongWitness

/-- The facts survive the run of a script. -/
theorem went (A : LongWitness j lib w wit items e depth fee d rate m)
    (h : Primed (j.under need) w m) (went : Went (j.under need) w w' cost m heap) :
    LongWitness j lib w' wit items e depth fee d rate heap :=
  ⟨A.needs, A.witness.kept fun x mem => ⟨⟨(went.inputs x).mpr (.inl mem.1), mem.2⟩,
    (h.stretch (loop_stretch went.spent)).1 x mem.1⟩, A.thin, A.freed.went went⟩

/-- They survive stores to the unused part of the stack. -/
theorem off (A : LongWitness j lib w wit items e depth fee d rate m)
    (h : Primed (j.under need) w m) (away : ∀ x, w.a.Off x → heap x = m x) :
    LongWitness j lib w wit items e depth fee d rate heap :=
  ⟨A.needs, A.witness.kept fun x mem => ⟨mem, away x (h.frame.off x mem.1)⟩, A.thin, A.freed⟩

end LongWitness

end BtcLean.Impl.ISA.RV64.Loop
