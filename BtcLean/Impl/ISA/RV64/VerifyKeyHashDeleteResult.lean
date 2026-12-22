import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReady

/-!
  # The checked RV64 return from Core FindAndDelete

  The result compares the caller's logical script and count with
  independent model functions. Execution ends with the actual RET.

  Checked claims:
  * DeleteScan.ready selects the same script and count as the model.
  * DeleteReady.returned restores the original caller at +396.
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


open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The same independent result and count that describe the temporary
script also describe the physical output at the common epilogue. -/
theorem DeleteScan.ready (h : DeleteScan hash signature
    (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)) data
    25 (Spend.keyHashMatches hash signature).length 536 s t)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    ∃ u, DeleteReady hash (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature))
      (Spend.keyHashMatches hash signature).length s u := by
  rw [Spend.findAndDelete_keyHashCode size, Spend.keyHashCode,
    (Spend.keyHashDeletion_count size bound).1] at h ⊢
  by_cases eq : signature = hash
  · subst signature
    rw [ite_eq_left rfl, ite_eq_left rfl] at h ⊢
    exact h.publish size
  rw [ite_eq_right eq, ite_eq_right eq] at h ⊢
  exact h.keepOriginal size

/-- The concrete deletion call has returned to the signature helper
with the original ABI, the exact match count and the independent script. -/
structure Deleted (hash signature : List UInt8) (s t : State) : Prop where
  /-- The complete path ends in a decoded and checked return. -/
  path : ∃ u, DeleteSteps s u ∧ Returns permissions u (· = t)
  /-- Control returns to the next instruction of the actual caller. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 396
  /-- The original register values outside the volatile set are restored. -/
  restored : GetOp.Restored s.regs t.regs
  /-- The first result register holds the number of matching pushes. -/
  count : t.regs 10 = word (Spend.keyHashMatches hash signature).length
  /-- The locking object holds precisely the independent deletion result. -/
  output : DeleteOutput (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature))
    s.mem t.mem
  /-- The fixed code and linkage cells remain mapped. -/
  image : ImageAt hash t.mem

/-- The linked deletion routine restores the original caller, using
the checked guard and the registers saved at the start of the scan. -/
theorem DeleteReady.returned {bits : Word} (h : DeleteReady hash
    (findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature))
    (Spend.keyHashMatches hash signature).length s t)
    (call : AtDelete array out s bits) (size : hash.length = 20)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    ∃ u, Deleted hash signature s u := by
  have code := h.image.mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  obtain ⟨pre, u, steps, decoded, jump, pc, regs, count, mem⟩ :=
    deleteReturn code (executable .findAndDelete (by decide +kernel)) h.regs h.saved
      call.live.1 (by rw [call.link]; decide) (h.image.field size rfl (by decide))
      (h.output.guard guard)
  rw [← h.pc] at steps
  exact ⟨u, ⟨t, h.steps, pre, u, steps, decoded, jump, rfl⟩, pc.trans call.link,
    regs, count, mem.symm ▸ h.output, mem.symm ▸ h.image⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
