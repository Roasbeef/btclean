import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterFinalCalls

/-!
  # Passing the first RV64 digest to the second SHA computation

  The first digest remains in the result buffer during Reset.
  The linked caller then passes this buffer to Write, relying on
  x10 returned by Reset to name the newly initialized receiver.

  Checked claims:
  * The measured second message contains the 32 first-pass digest bytes.
  * The same receiver starts empty and the result survives Reset.
  * Every Write response reaches the second Finalize setup.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {bytes script : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (respond)
open VerifyWitness (fill)


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked second Write reads the entire first digest in place
and uses the receiver pointer left in x10 by Reset. -/
theorem DigestFrame.rehashCall (h : DigestFrame entry s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 772) (receiver : s.regs 10 = context)
    (init : Core.Sha.Buffered s.mem context [])
    (first : Core.ScriptRange s.mem hashResult (hashResult + 32) (sha256 bytes)) :
    CheckedArrives permissions s fun t =>
      DigestFrame entry t ∧ Request [] (sha256 bytes) (coreRV64SignatureHashBase + 782) t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  have width := sha256_length bytes
  have assemble {t : State} (live : DigestFrame entry t) (mem : t.mem = s.mem)
      (target : t.pc = coreRV64Sha256WriteBase)
      (link : t.regs 1 = coreRV64SignatureHashBase + 782)
      (ctx : t.regs 10 = context) (ptr : t.regs 11 = hashResult) (len : t.regs 12 = 32) :
      DigestFrame entry t ∧ Request [] (sha256 bytes) (coreRV64SignatureHashBase + 782) t := by
    refine ⟨live, target, writeText (live.writes.image image) size,
      ⟨link, by decide, ex.2.field 782 2 (by decide)⟩, ctx,
      ⟨readable (by decide), writable (by decide) (by decide), by decide⟩,
      by rw [mem]; exact init, ⟨by rw [len, width]; rfl, by rw [width]; decide⟩, ?_, ?_, ?_⟩
    · rw [ptr, mem, len, width]
      exact ⟨readable (by decide), ShaReply.reads (by rw [width]; rfl) (by omega) first.contents⟩
    · rw [live.base.1]
      exact ⟨by decide, by decide, readable (by decide), writable (by decide) (by decide)⟩
    rw [ptr, live.base.1, width]
    exact ⟨away (by decide), away (by decide), away (by decide)⟩
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 772, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  refine ⟨_, .refl, assemble (h.same ?_ rfl) rfl rfl rfl receiver h.args.1 rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- Starting from the first Finalize response, Reset and Write
feed the first digest into the same receiver. Each allowed reply
reaches the second Finalize setup with x10 restored. -/
theorem DigestFrame.rehash (h : DigestFrame entry s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee)
    (pc : s.pc = coreRV64SignatureHashBase + 766)
    (first : Core.ScriptRange s.mem hashResult (hashResult + 32) (sha256 bytes)) :
    WriteThrough [] (sha256 bytes) (coreRV64SignatureHashBase + 782) s fun out =>
      out.pc = coreRV64SignatureHashBase + 782 ∧ out.regs 10 = context ∧
      DigestFrame entry out ∧ Core.Sha.Buffered out.mem context (sha256 bytes) := by
  obtain ⟨start, run, ready, ctx, kept, changes, init⟩ :=
    resetReceiver (h.writes.image image) size pc h.base.1 h.args.2 (h.writes.guard guard)
  have frame := h.advance kept changes.digest
  obtain ⟨call, path, live, request⟩ :=
    frame.rehashCall image size ready ctx init (changes.keepDigest first)
  refine ⟨call, run.trans path, request, ?_⟩
  intro out reply
  obtain ⟨link, receiver, restore, stream⟩ := request.returned reply
  have changed := request.changes (limit := hashFrame) reply (by rw [live.base.1])
  exact ⟨link, receiver, live.advance restore changed.digest, by simpa only [List.nil_append]
    using stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
