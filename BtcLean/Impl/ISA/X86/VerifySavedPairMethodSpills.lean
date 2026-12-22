import BtcLean.Impl.ISA.X86.VerifySavedPairMethodReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerCaller

/-!
  # Recovering the real interpreter's EvalChecksig call

  The temporary builder and FindAndDelete operate below the
  helper's original guard, six register slots and link. The
  method returns without touching these words.

  Checked claims:
  * The restored words belong to the actual OP_CHECKSIG call.
  * Only helper scratch, the signature allocation, the occupied
    end spill and the result byte may change outside that call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {origin target result signed checked call builder fin back : State}

open Eval.InlineInsert
variable {ip prev invoke : State}

/-- The real signature handler's call determines the saved registers,
guard, return link and all retained caller reads after key rejection. -/
theorem BadMethod.spills
    (h : BadMethod flags hash signature key ptr address origin target u entry back) :
    ∃ prev checked ip invoke,
      Matched flags signature key (Core.SequencePool.headers 4) ptr address origin target
        prev checked ∧
      SigInvocation flags hash signature key ptr address origin checked ip invoke ∧
      HelperSaved back.mem invoke.regs ∧
      readLE back.mem (helperSP + 120) 8 = readLE back.mem (0x6000 + 40) 8 ∧
      readLE back.mem (helperSP + 184) 8 = coreAMD64EvalScriptBase + 13704 ∧
      CheckerReads ip.mem back.mem := by
  obtain ⟨result, ⟨first, signed, request, run, gate, _⟩, failure, _, _⟩ := h
  obtain ⟨buffer, last, _, _, _, _, push, prior⟩ := request.path
  obtain ⟨prev, checked, ip, invoke, _, _, _, pass, inv, built, _, _⟩ := push
  obtain ⟨_, _, _, _, _, _, header, _⟩ := built.path
  have start := header.marker.start.start
  have frame : Scan.Framed last.mem back.mem findScratch 368 := by
    rw [failure.mem]
    intro a k away
    have low := away.storeField 0 288 (by decide)
    have spill := away.storeField 296 4 (by decide)
    exact (checkerGuardFrame entry _ _ (away.storeField 64 216 (by decide))).trans
      ((gate.call.reads _ _ low spill).trans ((prior.methodReads run _ _ low spill).trans
        (prior.returned.writes _ _ low (away.storeField 336 32 (by decide)))))
  refine ⟨prev, checked, ip, invoke, pass, inv, ?_, ?_, ?_, ?_⟩
  · unfold Scan.Framed at frame
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [HelperSaved, frame]
    exact built.pushed.saved
  · rw [frame _ _ (separate (by decide) (by decide) (by decide)),
      frame _ _ (separate (by decide) (by decide) (by decide))]
    exact built.pushed.guard
  · rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    exact built.pushed.link
  intro a n gap buf endPtr ok
  rw [frame a n (gap.storeField 3592 368 (by decide)),
    built.pushed.returned.reads a n (gap.storeField 3728 152 (by decide))
      (gap.storeField 3960 32 (by decide)) buf,
    start.path.frame a n (gap.storeField 3872 192 (by decide)), inv.mem]
  exact Eval.CheckSig.atCallRead _ _ (gap.storeField 4064 40 (by decide)) endPtr ok

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
