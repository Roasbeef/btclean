import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyMove

/-!
  # The result and frame of the RV64 legacy hash call

  The checker owns a 32-byte result area outside the callee's stack.
  Keep the two writable intervals separate so the local signature
  header between them has to survive the call.

  Checked claims:
  * Copying the constant preserves the loaded image and saved words.
  * After the linked jump and RET, the ABI and result address agree
    with the original call and the digest bytes are unchanged.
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


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {script signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

open VerifySequencePool (respond move)
open VerifySequenceFixture (readable writable)
open Tokenizer (Keeps)

/-- Only the inner frame and result array can change during hashing. -/
def HashWrites (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead hashFrame 832 a n → DisjointRead hashResult 32 a n →
    readLE heap a n = readLE m a n

/-- The common legacy return contract ties the saved link, result
pointer, memory changes and all digest bytes to a single final state. -/
structure HashPost (s t : State) (digest : Hash256) : Prop where
  /-- The return address is the checker's instruction following the call. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 316
  /-- The return preserves the link and every ABI callee-saved register. -/
  restored : GetOp.Restored s.regs t.regs
  /-- The returned pointer is the same result area passed at entry. -/
  result : t.regs 10 = hashResult
  /-- All other reads are unchanged. -/
  frame : HashWrites s.mem t.mem
  /-- All 32 bytes at the result address equal the requested digest. -/
  bytes : Core.ScriptRange t.mem hashResult (hashResult + 32) digest.bytes

/-- The result buffer is disjoint from the protected code and caller data. -/
theorem ConstantCopied.image [supplied : Core.CallerMemory (BitVec 64)]
    (h : ConstantCopied s t) (old : ScriptImage script s.mem) : ScriptImage script t.mem := by
  intro p loc
  have gap : DisjointRead hashResult 32 p 1 := by
    apply away
    have dest : hashResult.toNat = 29872 := rfl
    unfold staticByte at loc
    omega
  simpa [word] using (h.frame.byte gap (by decide : 0 < 1)).trans
    (by simpa [word] using old p loc)

/-- No saved word overlaps the destination of the constant copy. -/
theorem ConstantCopied.saved (h : ConstantCopied s t) (old : HashSaved r s.mem) :
    HashSaved r t.mem := by
  have frame := h.frame
  unfold Framed at frame
  simpa (disch := exact away (by decide)) only [HashSaved, frame] using old

variable {body : TxBody}

/-- The resumed instruction trace checks the canary and retires the
linked return with the same result pointer and all 32 copied bytes. -/
theorem ConstantCopied.finish [supplied : Core.CallerMemory (BitVec 64)]
    (h : ConstantCopied t u) (first : AtHashChoice body i method s t)
    (origin : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (args : HashArgs method s.mem s.regs) (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    Returns permissions u (fun out => HashPost s out Script.Sighash.one) := by
  have image := h.image (origin.trace first.path)
  obtain ⟨mapped, ex⟩ := image.signatureHash size
  obtain ⟨v, path, pc, mem, top, gp, tp⟩ := legacyCopyResume (r := u.regs) mapped ex
  rw [← h.pc] at path
  have keep : HashWrites s.mem u.mem := fun a n low high =>
    (h.frame a n high).trans (first.frame a n low)
  have current : readLE u.mem 0x6028 8 = 0xc0ffee :=
    (keep _ _ (away (by decide)) (away (by decide))).trans guard
  obtain ⟨_, _, _, _, _, _, _, _, _, _, global, thread, _⟩ := first.regs
  have back := hashReturn mapped ex (top.trans h.regs.1) (gp.trans (h.regs.2.1.trans global))
    (tp.trans (h.regs.2.2.trans thread)) (h.saved first.saved) args.2.1
    (by rw [args.1]; decide) (image.field size rfl (by decide)) current
  have site : (⟨coreRV64SignatureHashBase + 788, v.regs, u.mem⟩ : State) = v := by
    rw [← pc, ← mem]
  rw [site] at back
  obtain ⟨before, out, ran, ret, step, link, restored, result, same⟩ := back
  exact ⟨before, out, path.trans ran, ret, step, link.trans args.1, restored,
    result.trans args.2.2.1, by rw [same]; exact keep, by rw [same]; exact h.bytes⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
