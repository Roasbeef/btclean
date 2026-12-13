import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.SpendImages
import Std.Tactic.BVDecide

/-!
  # Initialized C++ statics on the RV64 Core path

  VerifyScript and EvalScript use the guard helper to test whether
  a static object has already been initialized. The initialized path
  loads one byte and executes a full fence. It touches no lock words.

  Checked claims:
  * From a nonzero guard byte the linked helper retires a compressed
    return with zero, unchanged memory and all registers other than
    x10 and x15 preserved.
-/

namespace BtcLean.Impl.ISA.RV64.Guard

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 8192

/-- Relocating an even call or link by an even offset preserves its low bit. -/
theorem aligned_add {a off : Word} (aligned : a.toNat % 2 = 0)
    (even : off &&& ~~~1 = off) : (a + off) &&& ~~~1 = a + off := by
  have bit : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [aligned]
  clear aligned
  bv_decide

/-- A loaded C++ guard whose first byte is nonzero needs no initialization.
The helper returns to its link with all data memory intact. -/
theorem returns_initialized {base : Word} {p : Permissions} {r : Nat → Word} {m : Memory}
    (mapped : Text.Mapped base coreRV64GuardAcquire m)
    (ex : TextAccess p base coreRV64GuardAcquire.size)
    (valid : DataAccess p.readable (r 10) 1) (init : readLE m (r 10) 1 ≠ 0)
    (link : r 1 &&& ~~~1 = r 1) :
    Returns p ⟨base, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 10 = 0 ∧ t.mem = m ∧
      ∀ j, j ≠ 10 → j ≠ 15 → t.regs j = r j) := by
  change RunToRetC (some p) ⟨base, r, m⟩ _
  have access : Need (some p)
      (fun p => TextAccess p base coreRV64GuardAcquire.size) :=
    Need.some.mpr ex
  rw [← BitVec.add_zero base]
  rv_block mapped
  refine ⟨valid, ?_⟩
  rw [ite_eq_left (by simpa using init)]
  rv_block mapped
  refine ⟨link, trivial, trivial, ?_⟩
  intro j a b
  simp [a, b]

end BtcLean.Impl.ISA.RV64.Guard
