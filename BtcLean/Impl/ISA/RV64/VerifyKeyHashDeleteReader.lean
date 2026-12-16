import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReadAccess

/-!
  # Linked RV64 opcode read in legacy signature removal

  The checked call passes both mutable references and selects the
  null-output mode. Its result comes from the original script suffix.

  Checked claims:
  * DeleteView.reader runs the pinned reader through the return at +308.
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

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (payToPubKeyHashScript)
open VerifySequenceFixture (readable writable)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Calling GetScriptOp returns the actual reader outcome on the
remaining bytes, while preserving the comparison registers. -/
theorem DeleteView.reader (h : DeleteView hash signature kept data r idx s.mem)
    (site : s.pc = coreRV64FindAndDeleteBase + 282)
    (regs : Remaining r s.regs idx kept.length removed)
    (size : hash.length = 20) (bound : idx ≤ 25) :
    CheckedArrives permissions s (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 308 ∧ Remaining r t.regs idx kept.length removed ∧
      readArea.Preserved 112 s.mem t.mem ∧
      Core.ReadResult (lockTail hash idx) (lockAt idx) (readLE t.mem (deleteFrame + 64) 8)
        (readLE t.mem (deleteFrame + 60) 4) (t.regs 10)) := by
  have code := h.inputs.image.mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  obtain ⟨u, path, pc, call, keep, mem⟩ :=
    readCall code (executable .findAndDelete (by decide +kernel)) regs h.inputs.length h.locals.1
  rw [← site] at path
  obtain ⟨got, guard⟩ := h.inputs.readerGuard call size
  obtain ⟨_, t, steps, _, jump, dest, abi, frame, res⟩ :=
    GetOp.checked_getScriptOp (h.readerEntry call size bound) got guard
      (h.inputs.readerAccess call size bound) (by rw [call.1]; decide) call.2.2.2.2.2
  have run := steps.tail jump
  rw [← pc, ← mem] at run
  rw [call.area] at frame
  rw [call.2.2.1, call.2.2.2.2.1] at res
  exact ⟨t, path.trans run, dest.trans call.1, keep.restored abi, frame, res⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
