import BtcLean.Impl.ISA.RV64.EvalSuccess
import BtcLean.Impl.ISA.RV64.VerifyPolicy

/-!
  # The oversized first push in the RV64 interpreter

  Checked claims:
  * A successful read of more than 520 bytes reaches the size failure.
  * The linked test reports status five only when a slot was supplied.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.Verify (report)

set_option maxRecDepth 65536

private def oversizeWindow := isa_region coreRV64EvalScript 5584 48

/-- The linked size error branch after the push length test. -/
def oversizeCode := oversizeWindow.val

/-- The error block starts at offset 5584 of the linked interpreter. -/
theorem oversizeCode_eq : oversizeCode = region coreRV64EvalScript 5584 48 :=
  oversizeWindow.property

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word}

/-- The size test branches before dispatch on a payload above 520 bytes. -/
theorem tooLarge (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (success : r 10 = 1)
    (large : 520 < (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = base + 5584 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 19 = r 19 ∧ t.mem = m) := by
  rv_block mapped
  rw [success, ite_eq_right (by decide)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using (Nat.not_le.mpr large))]
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- On the oversized payload branch the interpreter returns to
cleanup with false in s0 and writes status 5 only if requested. -/
theorem recordOversize (mapped : Text.Mapped base oversizeCode m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (out : r 19 ≠ 0 → DataAccess p.writable (r 19) 4)
    (ex : TextAccess p base oversizeCode.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + -5046 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 8 = 0 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = report m (r 19) 5) := by
  rw [← BitVec.add_zero base]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 19 = 0
  · rw [ite_eq_right (by simpa using absent), report, ite_eq_left absent]
    rv_block mapped
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
  rw [ite_eq_left (by simpa using absent), report, ite_eq_right absent]
  rv_block mapped
  refine ⟨out absent, ?_⟩
  have now : Text.Mapped base oversizeCode (storeLE 4 m (r 19) 5) := by
    intro i hi
    exact ((out absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 5).trans
      (mapped i hi)
  rv_block now
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩

end BtcLean.Impl.ISA.RV64.Eval
