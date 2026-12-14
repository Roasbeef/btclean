import BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionFrame
import BtcLean.Impl.ISA.RV64.EvalPayloadRelease

/-!
  # Core’s RV64 EQUALVERIFY error store

  Unlike an exceeded depth, the failed equality already left zero
  in s0. Follow the non-null status branch using the caller’s pointer.

  Checked claims:
  * The handler preserves the false verdict and writes code 11 before cleanup.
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

/-- A failed EQUALVERIFY reads the empty alternate stack, writes
SCRIPT_ERR_EQUALVERIFY and joins the cleanup with s0 still zero. -/
theorem reportFailure
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (status : r 19 = 0x4000) (failed : r 8 = 0)
    (first : readLE m (child sp + 336) 8 = 0) (last : readLE m (child sp + 344) 8 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 15818, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 538 ∧ t.regs 2 = child sp ∧
      t.regs 3 = r 3 ∧ t.regs 4 = r 4 ∧ t.regs 8 = 0 ∧
      t.regs 26 = 0 ∧ t.regs 25 = 0 ∧ t.mem = storeLE 4 m 0x4000 11) := by
  rv_window mapped ex
  rw [top, status, first, last, ite_eq_left (by decide)]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_window mapped ex
  rw [status]
  have write : DataAccess permissions.writable 0x4000 4 :=
    ⟨by decide, EngineWitness.interval (by decide) (fun _ lo hi => .inl ⟨lo, hi⟩)⟩
  refine resumeStore ex write mapped ?_
  intro current
  rv_window current ex
  exact ⟨_, .refl, rfl, top, rfl, rfl, failed, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
