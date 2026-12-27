import BtcLean.Impl.ISA.RV64.Reflect.CodeLoaded
import BtcLean.Impl.ISA.X86.Wide.Loaded

/-!
  # Parts of the machine code of a checked function on x86-64

  The checker runs the long stretches of a function. The other parts are
  executed step by step, and that needs their bytes as an array.

  Checked claims:
  * A part of a loaded function is loaded.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.X86

variable {c : CodeNumeral} {p : Permissions} {m : Memory}

/-- The bytes of `i` start `off` bytes after the first one of the function. -/
theorem Loaded.piece (code : c.Loaded (Wide.user p) m) (i : CodeImage) (off : Nat)
    (base : i.base = BitVec.ofNat 64 c.base + BitVec.ofNat 64 off)
    (inside : off + i.bytes.size ≤ c.size)
    (same : ∀ j < i.bytes.size, i.bytes[j]! = BitVec.ofNat 8 (c.code >>> (8 * (off + j)))) :
    Wide.Loaded p i m := by
  have size : c.bytes.size = c.size := by simp [CodeNumeral.bytes]
  have span := code.executable
  rw [size] at span
  refine ⟨fun j lt => ?_, ?_⟩
  · have at_ := code.mapped (off + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← base] at at_
    rw [at_, same j lt, getElem!_pos _ _ (by omega)]
    simp [CodeNumeral.bytes]
  · rw [base]
    exact span.field off _ inside

end BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral
