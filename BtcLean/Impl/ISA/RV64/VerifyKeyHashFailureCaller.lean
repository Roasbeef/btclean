import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureEval
import BtcLean.Impl.ISA.RV64.VerifyStackNullFinish
import BtcLean.Impl.ISA.RV64.VerifyOverItem

/-!
  # Restore the verifier after locking script evaluation

  The interpreter returns with the verifier's callee-saved registers intact.
  These registers select the original empty copy and the real cleanup path.

  Checked claims:
  * The false return reaches the main stack destructor without changing memory.
  * The saved registers and canary still support the verifier epilogue.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

open VerifySequenceFixture (regs)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The locking return restores the verifier's live registers, saved
frame and release code for either interpreter result. -/
theorem verifierFrom {q : Nat → Word} {script : List UInt8}
    (call : ∃ s, Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 q 328 (q 11) 344 s ∧
      s.regs = r)
    (frame : q 2 = sp + 720 ∧ q 1 &&& ~~~1 = q 1)
    (outer : Verify.Saved out.mem sp 0xc0ffee q) (key : readLE out.mem 0x6028 8 = 0xc0ffee)
    (restored : GetOp.Restored r out.regs)
    (image : ScriptImage script out.mem) (size : script.length ≤ 10000)
    (mapped : Text.Mapped coreRV64VerifyScriptBase coreRV64VerifyScript out.mem) :
    Verify.Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee q out.mem ∧
    Text.Mapped coreRV64VerifyScriptBase Verify.truthCode out.mem ∧
    TextAccess permissions coreRV64VerifyScriptBase Verify.truthCode.size ∧
    Verify.Live q sp 0x6028 out.regs := by
  obtain ⟨u, args, rfl⟩ := call
  obtain ⟨_, _, _, _, _, _, _, _, _, _, liveArgs⟩ := args
  have ex := executable .verify (by decide +kernel)
  have truth := region_mapped mapped 0 876
  have code := region_mapped mapped 0 612
  have read := region_span ex.2 (show 0 + 876 ≤ coreRV64VerifyScript.size by decide +kernel)
  have body := region_span ex.2 (show 0 + 612 ≤ coreRV64VerifyScript.size by decide +kernel)
  rw [BitVec.add_zero] at truth code read body
  have test : TextAccess permissions coreRV64VerifyScriptBase Verify.truthCode.size :=
    ⟨ex.1, read⟩
  have exec : TextAccess permissions coreRV64VerifyScriptBase Verify.part.size := ⟨ex.1, body⟩
  constructor
  · refine ⟨⟨code, exec, kept (by decide +kernel)⟩, ?_, ⟨readable (by decide), kept (by decide)⟩,
      by decide, frame, outer, access (by decide), kept (by decide), key⟩
    exact ⟨image.mapped size (imageIndex coreRV64SizedDeleteBase) rfl (by decide),
      executable .delete (by decide), kept (by decide)⟩
  obtain ⟨_, top, gp, tp, s0, s1, _, s3, s4, _, _, s7, s8, _⟩ := restored
  refine ⟨truth, test, ?_⟩
  simpa only [Verify.Live, top, gp, tp, s0, s1, s3, s4, s7, s8] using liveArgs

/-- The clear-flag locking return restores the original verifier state. -/
theorem Caller.verifier (caller : Caller r out.mem) (restored : GetOp.Restored r out.regs)
    (image : ImageAt hash out.mem) (size : hash.length = 20)
    (mapped : Text.Mapped coreRV64VerifyScriptBase coreRV64VerifyScript out.mem) :
    Verify.Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee regs out.mem ∧
    Text.Mapped coreRV64VerifyScriptBase Verify.truthCode out.mem ∧
    TextAccess permissions coreRV64VerifyScriptBase Verify.truthCode.size ∧
    Verify.Live regs sp 0x6028 out.regs :=
  verifierFrom caller.call (by decide) caller.outer caller.key restored image size mapped

/-- Returning zero after the comparison failure reaches the main stack
destructor with the saved verifier frame and the same memory. -/
theorem EqualFailure.start (fail : EqualFailure hash t out) (size : hash.length = 20) :
    Verify.Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee regs out.mem ∧
    CheckedArrives permissions out (fun a => a.pc = coreRV64VerifyScriptBase + 380 ∧
      Verify.Ready regs sp 0x6028 0 a.regs ∧ a.mem = out.mem) := by
  obtain ⟨_, pc, no, ⟨r, caller, restored⟩, image, _⟩ := fail
  obtain ⟨env, truth, test, current⟩ := caller.verifier restored image size
    (image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel))
  have path :=
    Verify.failedItem truth (readable (by decide)) (by decide) current no caller.copy test
  rw [← pc] at path
  exact ⟨env, path⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
