import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueView
import BtcLean.Impl.ISA.RV64.VerifyPlain
import BtcLean.Impl.ISA.RV64.VerifyStackOutcome
import BtcLean.Impl.ISA.RV64.VerifyTemplateEntry

/-!
  # The RV64 VerifyScript return after a true CHECKSIG

  The saved selector rules out P2SH. With verification flags clear,
  the template dispatcher takes the plain route. The verifier then
  releases the result byte and the entire four-slot array.

  Checked claims:
  * The linked template decision uses the original selector and flags.
  * The caller receives success through two sized deletes and the public return.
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

open Core.StackItems (withRegion withItems Owned restrictFresh)
open VerifySequenceFixture (live kept regs releases readable writable)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (low)

variable [supplied : Core.CallerMemory (BitVec 64)]

open Verify (templateLow)
open EngineWitness (Segment)

/-- The true branch uses the original status slot and reaches a
public return after deleting the single byte and its four-slot array. -/
theorem finishTrueStack (image : ImageAt hash m) (size : hash.length = 20)
    (env : Verify.Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee regs m)
    (copy : Verify.EmptyCopy m sp) (plain : readLE m (sp + 8) 8 = 0)
    (view : Verify.MainStack permissions live m sp (headers 4) 4 [(payload 2, [1])])
    (truth : Verify.TopChoice coreRV64VerifyScriptBase sp 0x6028 regs r m true s) :
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase
      sp (headers 4) 4 [(payload 2, [1])] s (fun final =>
        ∃ heap, Verify.Routed sp (templateLow sp) m heap ∧
          Verify.Decided regs live heap true final) := by
  have eq := truth.2.1
  subst m
  have mapped : Text.Mapped coreRV64VerifyScriptBase coreRV64VerifyScript s.mem :=
    image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel)
  have ex := executable .verify (by decide +kernel)
  have code := region_mapped mapped 0 1116
  have body := region_span ex.2 (show 0 + 1116 ≤ coreRV64VerifyScript.size by decide +kernel)
  rw [BitVec.add_zero] at code body
  have text : Verify.TemplateText permissions s.mem (templateLow sp)
      coreRV64VerifyScriptBase Verify.verdictCode :=
    ⟨code, ⟨ex.1, body⟩, away (by decide +kernel)⟩
  obtain ⟨t, path, frame, decision⟩ :=
    Verify.routePlain (low := templateLow sp) text.1 (away (by decide +kernel)) text.2.1
      env.frame.1 (writable (by decide) (by decide)) (by decide) (by decide) plain (by decide) truth
  have next := env.routed path frame (away (by decide)) (away (by decide))
  have stack := view.routed frame (kept (by decide)) (kept (by decide))
  have loaded := text.executed path
  have status : Verify.StatusSlot permissions live sp 0x6028 (headers 4) (regs 15) := by
    intro _
    exact ⟨⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩,
      kept (by decide), away (by decide), away (by decide), away (by decide)⟩
  obtain ⟨start, back, run, dest, dropped, before, final, tail, ret, step, result⟩ :=
    Verify.returnStackDecision (response := respond) next loaded.1 loaded.2.1 decision
      (copy.routed frame) frame.2.2.2 stack status (fun start _ _ => releases _ _ _ start)
  exact ⟨start, back, path.trans run, dest, dropped, before, final, tail, ret, step,
    t.mem, frame, result⟩

/-- Starting at the actual locking return, the true item passes the
final test and VerifyScript returns one with the error word cleared. -/
theorem TrueOutput.finish (h : TrueOutput hash signature key ptr address array v out)
    (size : hash.length = 20) :
    Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase
      sp array 4 [(payload 2, [1])] out (fun final =>
        ∃ heap, Verify.Routed sp (templateLow sp) out.mem heap ∧
          Verify.Decided regs live heap true final) := by
  obtain ⟨env, copy, plain, s, test, choice⟩ := h.test size
  have view := h.main
  obtain ⟨rfl, _, _, _, _, _, _, image, _⟩ := h
  obtain ⟨start, back, path, dest, dropped, done⟩ :=
    finishTrueStack image size env copy plain view choice
  exact ⟨start, back, test.trans path, dest, dropped, done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
