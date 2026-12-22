import RattleTruncatedEvalBranch

/-!
  # Core's failed GetOp result through the EvalScript return

  The physical store in the error handler and the subsequent guard
  load share the same RAM. The checked return uses the thread guard,
  return address and caller registers preserved across that store.

  Checked claims:
  * The measured thirty cycles begin at the reached reader test
    and retire the interpreter's actual RET with zero in RAX.
  * Reporting failure changes memory only by the store of 15.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)
open BtcLean.Impl.ISA.EvalImages
open Eval.Truncated (writeError writeError_read)

set_option maxRecDepth 65536

/-- For a failed first read and an aligned nonzero error slot, both
processors return to the checked caller in thirty cycles. The stack
and thread guard survive the four-byte write of status 15. -/
theorem truncated_eval_retire {p : RV64.Permissions} {m : Memory} {test : State}
    {base sp fs err ret data : Word} {r : Nat → Word} {bytes : List UInt8}
    (failure : Eval.Truncated.ReadFailure p m base sp fs err ret data r bytes test)
    (aligned : sp.toNat % 8 = 0) (tlsAligned : (fs + 40).toNat % 8 = 0)
    (nz : err ≠ 0) (word : err.toNat % 4 = 0) :
    ∃ back, Returns p test (· = back) ∧ Runs true { test with flags := .unknown } back 30 ∧
      back.pc = ret ∧ back.fsBase = fs ∧ GetOp.Restored r back.regs ∧
      back.regs 0 = 0 ∧ back.mem = storeLE 4 test.mem err 15 := by
  obtain ⟨pc, tls, bp, no, _, _, _, frame, _⟩ := failure
  have branch := truncated_eval_branch (f := test.flags) frame aligned nz word bp no
  have site : (⟨base + 533, test.regs, test.flags, test.mem, fs⟩ : State) = test := by
    rw [← pc, ← tls]
  have unknown : (⟨base + 533, test.regs, .unknown, test.mem, fs⟩ : State) =
      { test with flags := .unknown } := by rw [← pc, ← tls]
  rw [site, unknown] at branch
  obtain ⟨guard, path, run, target, seg, fp, verdict, mem⟩ := branch
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec
    (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have ready : Eval.Retained p guard.mem sp fs ret r := by
    rw [mem]
    apply frame.kept.after
    · intro off lo hi
      exact writeError_read (fun h => by simpa using (frame.out h).2.field off.toNat 8 hi)
    · exact writeError_read (fun h => (frame.apart h).1)
    exact writeError_read (fun h => (frame.apart h).2)
  have result := eval_retire (f := guard.flags) (Eval.preserve path code ex)
    frame.access aligned tlsAligned frame.stack ready fp ex
  have atGuard : (⟨base + 1438, guard.regs, guard.flags, guard.mem, fs⟩ : State) = guard := by
    rw [← target, ← seg]
  rw [atGuard, verdict] at result
  obtain ⟨_, _, back, checked, last, rfl, dest, thread, restored, zero, same⟩ := result
  refine ⟨back, Returns.prepend path checked, run.append last, dest, thread, restored, zero, ?_⟩
  rw [same, mem, writeError, ite_eq_right nz]

#assert_axioms truncated_eval_retire

end BtcLean.Impl.ISA.X86.Rattle
