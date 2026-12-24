import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperReturn
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerPreserved

/-!
  # The CHECKSIG helper returns to EvalScript

  Operation success and the signature decision travel in different
  places. EvalScript checks the helper result before it reads the
  Boolean in its own frame.

  Checked claims:
  * Either checker decision can be published and returned with the original ABI.
  * A malformed key leaves a zero byte and a successful helper status.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

/-- A checked helper return reaches EvalScript with an operation
success bit and a separate signature decision in the caller's stack. -/
structure HelperReturned (result : Bool) (t u v : State) : Prop where
  /-- Both the result store and the linked RET run from the checker return. -/
  path : Returns permissions u (· = v)
  /-- The link names the actual CHECKSIG continuation. -/
  pc : v.pc = coreRV64EvalScriptBase + 7352
  /-- The ABI still holds for the caller that invoked the helper. -/
  preserved : GetOp.Restored t.regs v.regs
  /-- The helper succeeded as an operation, for either decision. -/
  success : v.regs 10 = 1
  /-- The stored Boolean is the decision returned by the checker. -/
  resultByte : readLE v.mem (child sp + 202) 1 = if result then 1 else 0
  /-- This last store is the only change since the checker returned. -/
  mem : v.mem = decisionMemory u.mem result

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- If NULLFAIL is clear in the saved flag word, the actual decision reaches EvalScript. -/
theorem finishHelperWith {ctx : LoopFrame} (result : Bool)
    (clear : ctx.flags >>> 14 &&& 1 = 0)
    (call : VectorAtSigCall hash signature key ptr address array s t ctx)
    (size : hash.length = 20) (pc : u.pc = coreRV64EvalCheckSigBase + 530)
    (live : CheckLive array u.regs ctx.flags) (one : u.regs 24 = 1)
    (value : u.regs 10 = if result then 1 else 0) (fixed : GlobalRegs t.regs u.regs)
    (memory : CodeMemory hash signature key ptr address array t.regs u.mem) :
    ∃ v, HelperReturned result t u v := by
  have code := memory.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨a, path, loc, ok, stack, guard, gp, tp, mem⟩ :=
    publishResultWith result clear code ex live one value
  rw [← pc] at path
  obtain ⟨saved, length, cell⟩ := decisionPreserved result memory.saved memory.length memory.guard
  rw [← mem] at saved length cell
  have bound : (Spend.keyHashCode hash signature).length ≤ 25 := by
    rw [Spend.keyHashCode_length size]
    split <;> decide
  have link := call.args.2.1
  obtain ⟨pre, v, steps, ret, last, site, keep, pass, same⟩ :=
    returnCheckSig (path.mapped code ex.2) ex call.args.2.2.1 (by rw [link]; decide)
      ok stack guard (fixed.trans ⟨gp, tp⟩) saved length bound cell
  rw [← loc] at steps
  refine ⟨v, ⟨pre, v, path.trans steps, ret, last, rfl⟩, site.trans link,
    keep, pass, ?_, same.trans mem⟩
  rw [same, mem]
  cases result <;> simp [decisionMemory, readLE, storeLE]

/-- Given the actual Boolean and caller frame, the linked helper
publishes the decision and returns successfully to EvalScript. -/
theorem finishHelper (result : Bool)
    (call : VectorAtSigCall hash signature key ptr address array s t)
    (size : hash.length = 20) (pc : u.pc = coreRV64EvalCheckSigBase + 530)
    (live : CheckLive array u.regs) (one : u.regs 24 = 1)
    (value : u.regs 10 = if result then 1 else 0) (fixed : GlobalRegs t.regs u.regs)
    (memory : CodeMemory hash signature key ptr address array t.regs u.mem) :
    ∃ v, HelperReturned result t u v := by
  exact finishHelperWith result (by decide) call size pc live one value fixed memory

/-- With a matching hash but a malformed key, EvalScript observes a
successful helper return and a false signature bit. -/
theorem BadKey.finish (h : BadKey hash signature key ptr address array s t u)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ v, HelperReturned false t u v := by
  obtain ⟨call, _, fixed⟩ := h.preserved bound
  exact finishHelper false call size h.pc h.live h.one h.zero fixed h.memory

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
