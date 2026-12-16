import BtcLean.Impl.ISA.X86.VerifyUnlockTrueTest
import BtcLean.Impl.ISA.X86.VerifyUnlockFailureCleanup

/-!
  # The successful x86-64 CHECKSIG path returns from VerifyScript

  The saved template bits disable the two template calls. The verifier
  releases the one-byte item before the original four-slot allocation.

  Checked claims:
  * The checked public return restores the caller with RAX one and status zero.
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

/-- The verifier scans the surviving true byte, follows the disabled
template branch, releases both allocations and returns one with status zero. -/
theorem TrueEval.finish (h : TrueEval hash signature key ptr address array v u done t copy deep)
    (size : hash.length = 20) :
    ThroughStack permissions live respond coreAMD64VerifyScriptBase sp array 4
      [(payload 2, [1])] t (Decided registers live t.mem sp 0x6000 0x5000 0 true) := by
  obtain ⟨off, flags, script, wit⟩ := h.caller.choices
  obtain ⟨env, _⟩ := h.source.cleanup h.caller size
  obtain ⟨_, s, path, tested⟩ := h.test size
  have slot : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  have stop := h.stack.header.2.1
  rw [BitVec.add_assoc] at stop
  have inputs : TemplateInputs permissions t.mem sp (registers 6)
      (witness coreAMD64VerifyScriptBase (registers 2)) array (array + 24)
      false false true :=
    ⟨script, off, by rw [flags]; rfl, by rw [flags]; rfl, h.stack.header.1, stop,
      wit, by simp, by simp⟩
  obtain ⟨first, back, trace, loc, deletes, ret⟩ :=
    finishPlainChoice (h.source.verdict size) (by decide) inputs tested env slot
      (fun _ => held (by decide)) (held (by decide)) (fun _ a => a) h.stack h.caller.2.1
      (fun start _ _ => stackReleases _ start)
  exact ⟨first, back, path.trans trace, loc, deletes, ret⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
