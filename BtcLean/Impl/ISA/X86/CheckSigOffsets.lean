import BtcLean.Impl.ISA.Ranges

/-!
  # Slots of one frame

  A frame places its slots at fixed offsets from the stack pointer.

  Checked claims:
  * Slots with separate offsets have no common address.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word)

variable {sp : Word}

/-- Two slots with separate offsets are apart. -/
theorem offsets_apart {a b : Word} {i j : Nat} (one : i ≤ (b - a).toNat)
    (two : (b - a).toNat + j ≤ 2 ^ 64) : Apart (sp + a, i) (sp + b, j) := by
  have := Apart.behind (a := sp + a) (n := j) (k := i) (b - a) one two
  rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.sub_add_cancel] at this
  exact this.symm

end BtcLean.Impl.ISA.X86.CheckSig
