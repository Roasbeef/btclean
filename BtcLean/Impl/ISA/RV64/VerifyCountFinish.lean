import BtcLean.Impl.ISA.RV64.VerifyCountFrame
import BtcLean.Impl.ISA.RV64.VerifyFailedPk
import BtcLean.Impl.ISA.RV64.VerifyFailedSig

/-!
  # Interpreter failure from either interpreter to the caller

  The interpreter restores the verifier's register file.
  Its false result selects the cleanup path for two empty stacks.
  The verifier returns false and does not replace the status code.

  Checked claims:
  * Both linked continuations report false with the original error code.
  * The original caller recovers its registers and all reads outside
    the verifier, interpreter, reader and error slot.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {bias sp guard canary fn : Word} {s t : State}

/-- The caller receives false and the optional interpreter error. All reads outside
the three stack frames and optional output retain their entry values. -/
def LockingRejected (code : Word) (sp : Word) (r : Nat → Word) (m : Memory) (out : State) : Prop :=
  out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = 0 ∧
  (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = code.truncate 32) ∧
  ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
    readLE out.mem a n = readLE m a n

/-- After either interpreter returns false with both stacks
empty, the linked verifier restores its caller without further writes. -/
theorem returnAfterFailureAt {retPC object record : Word}
    (image : Text.Mapped (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript t.mem)
    (ex : TextAccess p (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript.size)
    (frames : Frames p sp) (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r retPC object record s)
    (site : retPC = 224 ∨ retPC = 328)
    (addr : t.pc = s.regs 1) (restored : GetOp.Restored s.regs t.regs) (no : t.regs 10 = 0)
    (headers : Stacks sp t.mem) (saved : Saved t.mem sp canary r)
    (valid : DataAccess p.readable guard 8) (value : readLE t.mem guard 8 = canary) :
    Returns p t (fun u => u.pc = r 1 ∧ GetOp.Restored r u.regs ∧
      u.regs 10 = 0 ∧ u.mem = t.mem) := by
  have truth := region_mapped image 0 876
  have code := region_mapped image 0 612
  have read := region_span ex.2 (show 0 + 876 ≤ coreRV64VerifyScript.size by decide +kernel)
  have body := region_span ex.2 (show 0 + 612 ≤ coreRV64VerifyScript.size by decide +kernel)
  rw [BitVec.add_zero] at truth code read body
  have test : TextAccess p (bias + coreRV64VerifyScriptBase) truthCode.size := ⟨ex.1, read⟩
  have exec : TextAccess p (bias + coreRV64VerifyScriptBase) part.size := ⟨ex.1, body⟩
  obtain ⟨_, ret, _, _, _, _, _, _, _, _, args⟩ := call
  obtain ⟨pc, rs, heap⟩ := t
  dsimp only at addr restored no saved headers truth code
  rw [ret] at addr
  subst pc
  obtain ⟨_, top, gp, tp, s0, s1, _, s3, s4, _, _, s7, s8, _⟩ := restored
  have live : Live r sp guard rs := by
    simpa only [Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using args
  rcases site with h | h <;> subst retPC
  · exact returns_failedSig truth code exec frames.1 (by have := frames.2.2.1; omega)
      stack link live no headers saved valid value test
  exact returns_failedPk truth code exec frames.1 (by have := frames.2.2.1; omega)
    stack link live no headers saved valid value test

/-- After the locking interpreter returns false with both stacks
empty, the linked verifier restores its caller without further writes. -/
theorem returnAfterFailure
    (image : Text.Mapped (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript t.mem)
    (ex : TextAccess p (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript.size)
    (frames : Frames p sp) (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (addr : t.pc = s.regs 1) (restored : GetOp.Restored s.regs t.regs) (no : t.regs 10 = 0)
    (headers : Stacks sp t.mem) (saved : Saved t.mem sp canary r)
    (valid : DataAccess p.readable guard 8) (value : readLE t.mem guard 8 = canary) :
    Returns p t (fun u => u.pc = r 1 ∧ GetOp.Restored r u.regs ∧
      u.regs 10 = 0 ∧ u.mem = t.mem) :=
  returnAfterFailureAt image ex frames stack link call (.inr rfl) addr restored no
    headers saved valid value

/-- The actual verifier continuation after either interpreter fails
preserves that error and returns false through its own checked return. -/
theorem finishFailedAt {code retPC object record : Word}
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r retPC object record s)
    (site : retPC = 224 ∨ retPC = 328)
    (intact : Intact r sp canary m s.mem)
    (key : DisjointRead (child sp + -112) 112 guard 8)
    (path : CheckedTrace p s t) (failed : Eval.Failed code s.regs s.mem (child sp) t)
    (frame : Stacks sp t.mem ∧ Saved t.mem sp canary r ∧
      ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
        readLE t.mem a n = readLE m a n) :
    Returns p t (LockingRejected code sp r m) := by
  obtain ⟨headers, saved, keep⟩ := frame
  have image := path.mapped (intact.1.mapped loaded.2.2.1 loaded.1) loaded.2.1.2
  have err := call.2.2.2.2.2.2.2.2.1
  obtain ⟨addr, restored, no, _, _, status⟩ := failed
  have valid := (keep _ _ env.value.2.2 key).trans env.value.2.1
  obtain ⟨before, out, rest, ret, step, pc, back, value, same⟩ :=
    returnAfterFailureAt image loaded.2.1 frames stack link call site addr restored no
      headers saved env.value.1 valid
  refine ⟨before, out, rest, ret, step, pc, back, value, ?_, ?_⟩
  · intro nz
    rw [same, status, err, report, ite_eq_right nz, readLE_store32]
  · rwa [same]

/-- The actual verifier continuation after a locking script failure
preserves that error and returns false through its own checked return. -/
theorem finishFailed {code : Word}
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (intact : Intact r sp canary m s.mem)
    (key : DisjointRead (child sp + -112) 112 guard 8)
    (path : CheckedTrace p s t) (failed : Eval.Failed code s.regs s.mem (child sp) t)
    (frame : Stacks sp t.mem ∧ Saved t.mem sp canary r ∧
      ∀ a n, Outside sp (r 15) a n → DisjointRead (child sp + -112) 112 a n →
        readLE t.mem a n = readLE m a n) :
    Returns p t (LockingRejected code sp r m) :=
  finishFailedAt loaded frames env stack link call (.inr rfl) intact key path failed frame

/-- The caller receives false and optional status 6 on a count error. -/
def CountRejected (sp : Word) (r : Nat → Word) (m : Memory) (out : State) : Prop :=
  LockingRejected 6 sp r m out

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
    Returns p t (CountRejected sp r m) :=
  finishFailed (code := 6) loaded frames env stack link call intact key path failed
    (countFrame env call intact failed)

end BtcLean.Impl.ISA.RV64.Verify
