import BtcLean.Impl.ISA.X86.VerifyUnlockTrueEval
import BtcLean.Impl.ISA.X86.VerifyStackTest
import BtcLean.Impl.ISA.X86.VerifySplitDecision

/-!
  # Scanning the actual x86-64 CHECKSIG top item

  The main stack still owns the allocated byte. Its value determines
  the next branch through the linked verifier loop.

  Checked claims:
  * The shared stack scanner reaches the true continuation at VerifyScript +950.
  * The loaded verifier also supplies executable text for the next branch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

/-- The final verifier branch is mapped, executable and disjoint
from the writable caller frame. -/
theorem Source.verdict (h : Source hash m deep) (size : hash.length = 20) :
    TemplateText permissions m sp coreAMD64VerifyScriptBase verdictCode := by
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have full := h.loaded (verifier small) (executable (by decide) (by decide +kernel))
    (held (by decide +kernel)) (by decide)
  have exec : UserSpan permissions.executable coreAMD64VerifyScriptBase
      coreAMD64VerifyScript.size := executable (by decide) (by decide +kernel)
  have code := region_mapped full 0 2080
  have ex := region_span exec (by decide +kernel : 0 + 2080 ≤ coreAMD64VerifyScript.size)
  rw [BitVec.add_zero, ← verdictCode_eq] at code ex
  exact ⟨code, ex, Eval.Payload.textAway (writable (by decide) (by decide)) ex⟩

/-- The byte from this interpreter return is the actual input to
the last-item scan. Its true value selects the template branch. -/
theorem TrueEval.test (h : TrueEval hash signature key ptr address array v u done t copy deep)
    (size : hash.length = 20) :
    CheckedArrives permissions t
      (TopChoice coreAMD64VerifyScriptBase sp 0x6000 (registers 9) array
        (array + 24) t.mem true) := by
  obtain ⟨code, ex, _⟩ := truthPrefix (h.source.verdict size) (held (by decide +kernel))
  obtain ⟨_, ⟨_, _, top, bp, status, _⟩, rsp, _, rbp, _, _, _, errReg⟩ := h.restored
  rw [top, BitVec.add_assoc] at rsp
  have eq : (⟨coreAMD64VerifyScriptBase + 523, t.regs, t.flags, t.mem, 0x6000⟩ : State) = t :=
    by rw [← h.pc, ← h.tls]
  rw [← eq]
  exact MainStack.test (items := []) (ptr := payload 2) (bytes := [1]) h.stack code
    (readable (by decide)) (writable (by decide) (by decide)) rsp (rbp.trans bp)
    (errReg.trans status) h.yes (by decide) ex

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
