import BtcLean.Impl.ISA.RV64.EvalSuccess
import BtcLean.Impl.ISA.RV64.VerifyPolicy

/-!
  # Reporting SCRIPT_ERR_BAD_OPCODE in the RV64 interpreter

  The failed-read branch loads both ends of the alternate stack,
  records false and writes status 15 if the caller requested it.

  Checked claims:
  * The error handler comes from the same pinned interpreter.
  * The only memory change on this branch is the optional status.
  * Both choices of error pointer reach the shared cleanup code
    and return false to the original caller.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.Verify (report)

set_option maxRecDepth 65536

private def failureWindow := isa_region coreRV64EvalScript 0 1424

/-- The interpreter prefix through the error handling blocks. -/
def failureCode := failureWindow.val

/-- The prefix consists of bytes from the linked interpreter. -/
theorem failureCode_eq : failureCode = region coreRV64EvalScript 0 1424 :=
  failureWindow.property

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary err a : Word} {n : Nat}

/-- On the failed push branch the interpreter returns to
cleanup with false in s0 and writes status 15 only if requested. -/
theorem recordFailedRead (mapped : Text.Mapped base failureCode m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (bad : r 10 = 0)
    (alt : readLE m (r 2 + 336) 8 = 0) (last : readLE m (r 2 + 344) 8 = 0)
    (out : r 19 ≠ 0 → DataAccess p.writable (r 19) 4)
    (ex : TextAccess p base failureCode.size) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = base + 538 ∧ t.regs 2 = r 2 ∧ t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧
      t.regs 8 = 0 ∧ t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = report m (r 19) 15) := by
  rv_block mapped
  rw [bad, ite_eq_left (by decide)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases absent : r 19 = 0
  · rw [ite_eq_left (by simpa using absent), report, ite_eq_left absent]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩
  · rw [ite_eq_right (by simpa using absent), report, ite_eq_right absent]
    rv_block mapped
    refine ⟨out absent, ?_⟩
    have now : Text.Mapped base failureCode (storeLE 4 m (r 19) 15) := by
      intro i hi
      exact ((out absent).2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m 15).trans
        (mapped i hi)
    rv_block now
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, alt, last, rfl⟩

/-- The failed-read branch returns false to the original caller,
restores all saved registers and reports SCRIPT_ERR_BAD_OPCODE. -/
theorem returns_failedRead (frame : ExitFrame p m heap base sp guard canary r)
    (bad : regs 10 = 0)
    (top : regs 2 = sp) (gp : regs 3 = r 3) (tp : regs 4 = r 4) (error : regs 19 = r 16) :
    Returns p ⟨base + 400, regs, heap⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧ t.mem = report heap (r 16) 15) := by
  have image := frame.image
  have ex := frame.exec
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span ex.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have bodyEx : TextAccess p base body.size := ⟨ex.1, fetch⟩
  have more : 0 + 1424 ≤ coreRV64EvalScript.size := by decide +kernel
  have prefixMap := region_mapped image 0 1424
  have prefixFetch := region_span ex.2 more
  rw [BitVec.add_zero, ← failureCode_eq] at prefixMap
  rw [BitVec.add_zero] at prefixFetch
  have ext : TextAccess p base failureCode.size := by
    rw [failureCode_eq]
    exact ⟨ex.1, prefixFetch⟩
  have write : regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4 := by
    rw [error]
    exact fun h => (frame.out h).1
  obtain ⟨⟨pc, rs, mem⟩, run, addr, held, gp', tp', no, cur, endAlt, same⟩ :=
    recordFailedRead prefixMap (top.symm ▸ frame.access) (top.symm ▸ frame.aligned)
      bad (top.symm ▸ frame.alt) (top.symm ▸ frame.last) write ext
  dsimp only at addr held gp' tp' no cur endAlt same
  rw [error] at same
  subst pc mem
  apply Returns.prepend run
  have result := retireStatus (code := 15) frame (run.mapped mapped bodyEx.2) bodyEx
    (held.trans top) (gp'.trans gp) (tp'.trans tp) cur endAlt
  rw [no] at result
  exact result

end BtcLean.Impl.ISA.RV64.Eval
