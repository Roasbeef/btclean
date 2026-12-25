import BtcLean.Impl.ISA.RV64.HasherEnv

/-!
  # A control point in a hashing routine

  Between calls the routine keeps its live pointers in callee-saved
  registers. A point records them with the program counter, the stack
  and a bound on every byte changed so far.

  Checked claims:
  * A point is also a point relative to its own memory.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

/-- The routine's control state at a fixed offset, with a bound on all
bytes changed since the memory `m`. -/
structure Point (R : Routine) (sp : Word) (m : Memory) (rs : List (Word × Nat)) (g : Nat → Word)
    (off : Word) (t : State) : Prop where
  /-- The program counter in the routine. -/
  pc : t.pc = R.base + off
  /-- The stack pointer is at the bottom of the frame. -/
  top : t.regs 2 = sp
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, t.regs j = g j
  /-- Only the listed ranges have changed. -/
  mem : Changes rs m t.mem

/-- A point is also a point relative to its own memory. -/
theorem Point.rebase {R : Routine} {sp off : Word} {m : Memory} {rs : List (Word × Nat)}
    {g : Nat → Word} {t : State} (h : Point R sp m rs g off t) (qs : List (Word × Nat)) :
    Point R sp t.mem qs g off t := ⟨h.pc, h.top, h.kept, Changes.refl⟩

end BtcLean.Impl.ISA.RV64.Hasher
