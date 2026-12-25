import BtcLean.Impl.ISA.X86.HasherEnv
import BtcLean.Impl.ISA.X86.HasherTexts
import BtcLean.Impl.ISA.X86.StackRoom

/-!
  # The stack of nested x86-64 hash routines

  The stack of a routine includes the frames of its calls and the bytes that
  the services use below them.

  Checked claims:
  * The stack of a call lies in the stack of its caller.
  * With its code mapped, a routine with enough stack has the environment
    that its proof requires.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Eval.WitnessHash (below)
open Hasher (Env Routine Texts)

variable {p : Permissions} {depth size above low part over : Nat} {sp d a : Word} {m : Memory}
  {codes : List (Word × Array (BitVec 8))} {R : Routine}

private theorem shifted (sp d : Word) (n : Nat) :
    sp + d - BitVec.ofNat 64 n = sp + (d - BitVec.ofNat 64 n) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- The stack of a call whose frame starts at offset `d`. -/
theorem StackRoom.nested (h : StackRoom p depth size above sp) (d : Word)
    (even : d.toNat % 16 = 0)
    (fit : (d - BitVec.ofNat 64 low + BitVec.ofNat 64 depth).toNat + (low + part) ≤
      depth + size)
    (link : (d - BitVec.ofNat 64 low + BitVec.ofNat 64 depth).toNat + (low + part + over) ≤
      depth + size + above) :
    StackRoom p low part over (sp + d) :=
  ⟨h.vector d even, shifted sp d low ▸ h.load _ _ link, shifted sp d low ▸ h.store _ _ fit⟩

/-- The bottom of the stack block of a routine. -/
theorem below_bottom (sp : Word) : sp - BitVec.ofNat 64 4104 = sp + below.1 := by
  rw [BitVec.sub_eq_add_neg]
  exact congrArg (sp + ·) (by decide)

/-- A caller range is apart from the stack in the form that the walk uses. -/
theorem Hasher.Foreign.apart {n : Nat} (h : Hasher.Foreign R p sp a n) :
    DisjointRead (sp - BitVec.ofNat 64 4104) R.size a n := below_bottom sp ▸ h.2

/-- The environment of a routine. -/
theorem StackRoom.env (h : StackRoom p 4104 size above sp) (texts : Texts codes p m)
    (mem : (R.base, R.code) ∈ codes) (fit : R.size = 4104 + size) : Env R p sp m := by
  refine ⟨texts.routines _ mem, texts.services, h.aligned, ?_, ?_⟩
  · rw [← below_bottom, fit]
    simpa using h.read.field 0 (4104 + size) (by omega)
  · rw [← below_bottom, fit]
    exact h.write

end BtcLean.Impl.ISA.X86
