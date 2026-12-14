import BtcLean.Impl.ISA.RV64.EvalCountError

/-!
  # Reporting SCRIPT_ERR_BAD_OPCODE in the RV64 interpreter

  The invalid opcode branch loads both ends of the alternate stack,
  records false and writes status 15 if the caller requested it.

  Checked claims:
  * The only memory change on this branch is the optional status.
  * Both choices of error pointer reach the shared cleanup code
    and return false to the original caller.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.Verify (report)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary err a : Word} {n : Nat}

/-- On the invalid opcode error branch the interpreter returns to
cleanup with false in s0 and writes status 15 only if requested. -/
theorem recordInvalid (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (out : r 19 ≠ 0 → DataAccess p.writable (r 19) 4)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 840, r, m⟩ (fun t =>
      t.pc = base + 538 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 8 = 0 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = report m (r 19) 15) := by
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 19 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
  · rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
    rv_block mapped
    refine ⟨out absent, ?_⟩
    have now : Text.Mapped base body (storeLE 4 m (r 19) 15) := by
      intro i hi
      exact ((out absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 15).trans
        (mapped i hi)
    rv_block now
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩

/-- The invalid opcode branch returns false to the original caller,
restores all saved registers and reports SCRIPT_ERR_BAD_OPCODE. -/
theorem returns_invalidError (frame : ExitFrame p m heap base sp guard canary r)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16) :
    Returns p ⟨base + 840, regs, heap⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = report heap (r 16) 15) :=
  returns_afterReport frame top gp tp error recordInvalid

end BtcLean.Impl.ISA.RV64.Eval
