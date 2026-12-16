import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseHeader
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFailureCaller
import BtcLean.Impl.ISA.RV64.VerifyFalse

/-!
  # The verifier reads a null top item

  EvalScript returned success. VerifyScript reads the sole item in
  an array whose capacity still exceeds its size. A zero length makes
  the top false without a read from the payload pointer.

  Checked claims:
  * The verifier checks the returned item and writes status two
    before entering cleanup.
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

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The verifier tests the empty top item and writes the false-result
error before starting destruction of the four-slot array. -/
theorem FalseOutput.test (h : FalseOutput hash signature key ptr address array v out)
    (size : hash.length = 20) :
    Verify.Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee regs out.mem ∧
    CheckedArrives permissions out (fun a => a.pc = coreRV64VerifyScriptBase + 380 ∧
      Verify.Ready regs sp 0x6028 0 a.regs ∧ a.mem = storeLE 4 out.mem 0x4000 2) := by
  have ⟨head, item, slots⟩ := h.headersAt
  obtain ⟨rfl, z, _, _, pc, ok, ⟨r, caller, restored⟩, image, _⟩ := h
  obtain ⟨env, truth, test, current⟩ := caller.verifier restored image size
    (image.mapped size (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel))
  have tail : readLE out.mem (sp + 64) 8 = headers 4 + 24 := head.2.1
  have empty : Core.ScriptRange out.mem 0 0 [] := ⟨rfl, by decide, by simp⟩
  have safe : Span permissions.readable 0 ([] : List UInt8).length := readable (by decide)
  have first : DataAccess permissions.readable (headers 4) 8 :=
    ⟨by decide, by simpa using slots.1.2.1.field 0 8 (by decide)⟩
  have second : DataAccess permissions.readable (headers 4 + 8) 8 :=
    ⟨by decide, slots.1.2.1.field 8 8 (by decide)⟩
  obtain ⟨a, steps, loc, mem, args, _⟩ :=
    Verify.topItem truth (readable (by decide)) (by decide) current ok head.1 tail (by decide)
      first second item.1 item.2.1 empty safe test
  rw [← pc] at steps
  change a.pc = coreRV64VerifyScriptBase + 362 at loc
  have status : DataAccess permissions.writable (regs 15) 4 :=
    ⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩
  obtain ⟨start, path, dest, ready, written⟩ :=
    Verify.rejectItem env.code.1 env.frame.1 (by decide) args caller.copy
      (fun _ => status) env.code.2.1
  rw [← loc, ← mem] at path
  exact ⟨env, start, steps.trans path, dest, ready, written⟩

/-- The failed key shape leads to the same checked empty-item
test and error report. -/
theorem FalseEval.test (h : FalseEval hash signature key ptr address array s out)
    (size : hash.length = 20) :
    Verify.Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee regs out.mem ∧
    CheckedArrives permissions out (fun a => a.pc = coreRV64VerifyScriptBase + 380 ∧
      Verify.Ready regs sp 0x6028 0 a.regs ∧ a.mem = storeLE 4 out.mem 0x4000 2) := by
  obtain ⟨_, result⟩ := h.output
  exact result.test size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
