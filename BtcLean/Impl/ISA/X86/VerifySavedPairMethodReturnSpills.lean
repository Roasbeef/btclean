import BtcLean.Impl.ISA.X86.VerifySavedPairMethodReturnResult
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerCaller

/-!
  # Preserving the original EvalChecksig spills

  The deeper writer frame stays below the guard and register saves.
  Retain live reads outside the signature buffer and two local slots.

  Checked claims:
  * The actual EvalScript call supplied the restored words.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The real signature handler's call determines the saved registers,
guard, return link and all retained caller reads after verification. -/
theorem ReturnedMethod.spills
    (h : ReturnedMethod flags hash signature key ptr address origin target u z back ok) :
    ∃ prev checked ip invoke,
      Matched flags signature key (Core.SequencePool.headers 4) ptr address origin target
        prev checked ∧
      SigInvocation flags hash signature key ptr address origin checked ip invoke ∧
      HelperSaved back.mem invoke.regs ∧
      readLE back.mem (helperSP + 120) 8 = readLE back.mem (0x6000 + 40) 8 ∧
      readLE back.mem (helperSP + 184) 8 = coreAMD64EvalScriptBase + 13704 ∧
      CheckerReadsAfter (some (AfterVerification signature key ptr address))
        ip.mem back.mem true := by
  obtain ⟨result, entry, ⟨first, signed, request, run, gate, _⟩, changed, _⟩ := h.preserved
  obtain ⟨buffer, last, _, _, _, _, push, prior⟩ := request.path
  obtain ⟨prev, checked, ip, invoke, _, _, _, pass, inv, built, _, _⟩ := push
  obtain ⟨_, _, _, _, _, _, header, _⟩ := built.path
  have start := header.marker.start.start
  have old : Scan.Framed last.mem (checkerSaves entry) findScratch 368 := by
    intro a k away
    have low := away.storeField 0 288 (by decide)
    have spill := away.storeField 296 4 (by decide)
    exact (checkerGuardFrame entry _ _ (away.storeField 64 216 (by decide))).trans
      ((gate.call.reads _ _ low spill).trans ((prior.methodReads run _ _ low spill).trans
        (prior.returned.writes _ _ low (away.storeField 336 32 (by decide)))))
  have frame : AfterBuilder (some (AfterVerification signature key ptr address))
      last.mem back.mem true := by
    intro a k area gap
    exact (changed a k area (gap.storeField 0 5184 (by decide))).trans
      (old _ _ ((CheckerGap.base gap).storeField 960 368 (by decide)))
  refine ⟨prev, checked, ip, invoke, pass, inv, ?_, ?_, ?_, ?_⟩
  · simp (disch := first | exact held (by decide) |
      exact separate (by decide) (by decide) (by decide)) only
      [HelperSaved, frame.read]
    exact built.pushed.saved
  · rw [frame.read _ _ (held (by decide)) (separate (by decide) (by decide) (by decide)),
      frame.read _ _ (held (by decide)) (separate (by decide) (by decide) (by decide))]
    exact built.pushed.guard
  · rw [frame.read _ _ (held (by decide)) (separate (by decide) (by decide) (by decide))]
    exact built.pushed.link
  intro a n area outer buf endPtr slot
  have gap := ScratchGap.outer outer
  rw [frame.read a n area (ScratchGap.builder outer),
    built.pushed.returned.reads a n (gap.storeField 3728 152 (by decide))
      (gap.storeField 3960 32 (by decide)) buf,
    start.path.frame a n (gap.storeField 3872 192 (by decide)), inv.mem]
  exact Eval.CheckSig.atCallRead _ _ (gap.storeField 4064 40 (by decide)) endPtr slot

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
