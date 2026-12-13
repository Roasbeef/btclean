import BtcLean.Impl.ISA.RV64.VerifyCountFrame
import BtcLean.Impl.ISA.RV64.VerifyFailedPk

/-!
  # Operation-count failure from the locking interpreter to the caller

  The locking interpreter restores the verifier's register file.
  Its false result selects the cleanup path for two empty stacks.
  The verifier returns false and does not replace the status code.

  Checked claims:
  * The linked return reports false with optional status 6.
  * The original caller recovers its registers and all reads outside
    the verifier, interpreter, reader and error slot.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {bias sp guard canary fn : Word} {s t : State}

/-- The caller receives false and optional status 6. All reads outside
the three stack frames and optional output retain their entry values. -/
def CountRejected (sp : Word) (r : Nat → Word) (m : Memory) (out : State) : Prop :=
  out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = 0 ∧
  (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = 6) ∧
  ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
    readLE out.mem a n = readLE m a n

/-- The actual verifier continuation after a locking script count error
preserves that error and returns false through its own checked return. -/
theorem finishCount
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (intact : Intact r sp canary m s.mem)
    (key : DisjointRead (child sp + -112) 112 guard 8)
    (path : CheckedTrace p s t) (failed : Eval.OverCount s.regs s.mem (child sp) t) :
    Returns p t (CountRejected sp r m) := by
  obtain ⟨headers, saved, keep⟩ := countFrame env call intact failed
  have image := path.mapped (intact.1.mapped loaded.2.2.1 loaded.1) loaded.2.1.2
  have ex := loaded.2.1
  have truth := region_mapped image 0 876
  have code := region_mapped image 0 612
  have read := region_span ex.2 (show 0 + 876 ≤ coreRV64VerifyScript.size by decide +kernel)
  have body := region_span ex.2 (show 0 + 612 ≤ coreRV64VerifyScript.size by decide +kernel)
  rw [BitVec.add_zero] at truth code read body
  have test : TextAccess p (bias + coreRV64VerifyScriptBase) truthCode.size := ⟨ex.1, read⟩
  have exec : TextAccess p (bias + coreRV64VerifyScriptBase) part.size := ⟨ex.1, body⟩
  obtain ⟨_, ret, _, _, _, _, _, _, err, _, args⟩ := call
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨addr, restored, no, temp, _, status⟩ := failed
  dsimp only at addr restored no status keep saved headers truth code
  rw [ret] at addr
  subst pc
  obtain ⟨_, top, gp, tp, s0, s1, _, s3, s4, _, _, s7, s8, _⟩ := restored
  have live : Live r sp guard rs := by
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
  have valid := (keep _ _ env.value.2.2 key).trans env.value.2.1
  obtain ⟨before, out, rest, ret, step, pc, back, value, same⟩ :=
    returns_failedPk truth code exec frames.1 (by have := frames.2.2.1; omega)
      stack link live no headers saved env.value.1 valid test
  refine ⟨before, out, rest, ret, step, pc, back, value, ?_, ?_⟩
  · intro nz
    rw [same, status, err, report, ite_eq_right nz, readLE_store32]
    rfl
  · rwa [same]

end BtcLean.Impl.ISA.RV64.Verify
