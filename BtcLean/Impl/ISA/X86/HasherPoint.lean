import BtcLean.Impl.ISA.X86.HasherRoutine
import BtcLean.Impl.ISA.X86.WitnessHashPoint

/-!
  # A control point in an x86-64 hashing routine

  Between calls the routine keeps its live pointers in callee-saved
  registers. A point records them with the program counter, the stack
  and a bound on every byte changed so far.

  Checked claims:
  * A point is also a point relative to its own memory.
-/

namespace BtcLean.Impl.ISA.X86.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Eval.WitnessHash (saved)

/-- The routine's control state at a fixed offset, with a bound on all
bytes changed since the memory `m`. -/
structure Point (R : Routine) (sp fs : Word) (m : Memory) (rs : List (Word × Nat))
    (g : Nat → Word) (off : Word) (t : State) : Prop where
  /-- The program counter in the routine. -/
  pc : t.pc = R.base + off
  /-- The stack pointer is at the bottom of the frame. -/
  top : t.regs 4 = sp
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, t.regs j = g j
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- Only the listed ranges have changed. -/
  mem : Changes rs m t.mem

/-- A point is also a point relative to its own memory. -/
theorem Point.rebase {R : Routine} {sp fs off : Word} {m : Memory} {rs : List (Word × Nat)}
    {g : Nat → Word} {t : State} (h : Point R sp fs m rs g off t) (qs : List (Word × Nat)) :
    Point R sp fs t.mem qs g off t :=
  ⟨h.pc, h.top, h.kept, h.tls, h.direction, Changes.refl⟩

end BtcLean.Impl.ISA.X86.Hasher
