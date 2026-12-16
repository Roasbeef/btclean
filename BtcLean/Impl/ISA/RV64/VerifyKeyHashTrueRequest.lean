import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultInstall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanReady

/-!
  # The RV64 CHECKSIG allocation for a true result

  The one-byte result uses the buffer released by EQUALVERIFY.
  Only the checked call site with the exact size can use this reply.

  Checked claims:
  * The nonempty branch passes the saved length one to operator new.
  * The scoped allocator returns the expected address only for size one.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

/-- The linked branch for length one reaches operator new with the
saved length, the original stack pointer and the CHECKSIG return address. -/
theorem trueResultRequest
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (positive : r 13 = 1)
    (saved : readLE m (child sp + 120) 8 = 1) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7508, r, m⟩ (fun t =>
      t.pc = coreRV64OperatorNewBase ∧ t.regs 1 = coreRV64EvalScriptBase + 7526 ∧
      t.regs 10 = 1 ∧ t.regs 25 = r 25 ∧ t.regs 26 = r 26 ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [positive, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [top, saved]
  refine ⟨access (by decide), _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- The one-byte request resumes CHECKSIG with the reusable payload address. -/
theorem trueResultReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64EvalScriptBase + 7526) (length : s.regs 10 = 1) :
    respond s = some (VerifyWitness.allocate s (payload 2)) := by
  rw [VerifySequencePool.atNew pc, VerifySequencePool.allocation, link, length]
  rfl

/-- The same return address admits no reply for a different width. -/
theorem trueResult_wrongSize (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64EvalScriptBase + 7526) (bad : s.regs 10 ≠ 1) :
    respond s = none := by
  rw [VerifySequencePool.atNew pc, VerifySequencePool.allocation, link]
  simp only [bad, and_false]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
