import BtcLean.Impl.ISA.RV64.EvalSuccess
import BtcLean.Impl.ISA.RV64.VerifyPolicy

/-!
  # Reporting SCRIPT_ERR_OP_COUNT in the RV64 interpreter

  The over-limit branch loads both ends of the alternate stack,
  records false and writes status 6 if the caller requested it.

  Checked claims:
  * The only memory change on this branch is the optional status.
  * The shared cleanup restores the caller after a checked status write.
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

/-- On the operation-count error branch the interpreter returns to
cleanup with false in s0 and writes status 6 only if requested. -/
theorem recordCount (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (out : r 19 ≠ 0 → DataAccess p.writable (r 19) 4)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 742, r, m⟩ (fun t =>
      t.pc = base + 538 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 8 = 0 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = report m (r 19) 6) := by
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 19 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
  · rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
    rv_block mapped
    refine ⟨out absent, ?_⟩
    have now : Text.Mapped base body (storeLE 4 m (r 19) 6) := by
      intro i hi
      exact ((out absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 6).trans
        (mapped i hi)
    rv_block now
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩

/-- A checked error path that records false and the optional status
at the common cleanup site returns that status with the caller restored. -/
theorem returns_afterReport {off status : Word}
    (frame : ExitFrame p m heap base sp guard canary r)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16)
    (take : Text.Mapped base body heap →
      Span p.readable (regs 2) 1744 → (regs 2).toNat % 8 = 0 →
      readLE heap (regs 2 + 336) 8 = 0 → readLE heap (regs 2 + 344) 8 = 0 →
      (regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4) → TextAccess p base body.size →
      CheckedArrives p ⟨base + off, regs, heap⟩ (fun t =>
        t.pc = base + 538 ∧ t.regs 2 = regs 2 ∧ t.regs 3 = regs 3 ∧ t.regs 4 = regs 4 ∧
        t.regs 8 = 0 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = report heap (regs 19) status)) :
    Returns p ⟨base + off, regs, heap⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧
      t.mem = report heap (r 16) status) := by
  have image := frame.image
  have ex := frame.exec
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span ex.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have bodyEx : TextAccess p base body.size := ⟨ex.1, fetch⟩
  have write : regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4 := by
    rw [error]
    exact fun h => (frame.out h).1
  obtain ⟨⟨pc, rs, mem⟩, run, addr, held, gp', tp', no, cur, endAlt, same⟩ :=
    take mapped (top.symm ▸ frame.access) (top.symm ▸ frame.aligned)
      (top.symm ▸ frame.alt) (top.symm ▸ frame.last) write bodyEx
  dsimp only at addr held gp' tp' no cur endAlt same
  rw [error] at same
  subst pc mem
  apply Returns.prepend run
  have result := retireStatus (code := status) frame (run.mapped mapped bodyEx.2) bodyEx
    (held.trans top) (gp'.trans gp) (tp'.trans tp) cur endAlt
  rw [no] at result
  exact result

/-- The over-limit branch returns false to the original caller,
restores all saved registers and reports SCRIPT_ERR_OP_COUNT. -/
theorem returns_countError (frame : ExitFrame p m heap base sp guard canary r)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16) :
    Returns p ⟨base + 742, regs, heap⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = report heap (r 16) 6) :=
  returns_afterReport frame top gp tp error recordCount

end BtcLean.Impl.ISA.RV64.Eval
