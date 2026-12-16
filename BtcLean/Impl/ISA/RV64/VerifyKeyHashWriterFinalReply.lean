import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterFinalRequest

/-!
  # The RV64 signing digest in the result area

  The two Finalize responses use the same memory rule. Each
  materializes the digest at the caller's actual output pointer.
  The intervening Reset cannot change those bytes.

  Checked claims:
  * Any admitted response preserves the saved frame.
  * Each byte in the buffer is the independent SHA-256 byte.
  * A subsequent receiver update leaves the digest in place.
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
variable {bytes hash : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (respond)
open VerifyWitness (fill)


/-- Every Finalize response returns to its real link with the
complete SHA digest at the caller's output and preserves its frame. -/
theorem FinalRequest.returned (h : FinalRequest bytes ret s)
    (live : DigestFrame entry s) (reply : FinalReply s t) :
    t.pc = ret ∧ DigestFrame entry t ∧
      Core.ScriptRange t.mem hashResult (hashResult + 32) (sha256 bytes) := by
  obtain ⟨pc, kept, frame⟩ := reply
  rw [h.args.1, h.args.2, h.stack.1] at frame
  have changes : DigestChanges s.mem t.mem := fun a n low ctx dst =>
    (frame a n low).trans (Core.Sha.finalizeRead ctx dst)
  have len := sha256_length bytes
  refine ⟨pc.trans h.link.1, live.advance kept changes, ⟨?_, ?_, ?_⟩⟩
  · rw [len]
    rfl
  · omega
  intro j hj
  exact (frame.byte h.apart.2 (hj.trans_le len.le)).trans
    (h.stream.digest h.result.2 j hj)

/-- The checked private stores of Reset cannot replace the first
digest that the following Write will read. -/
theorem Changes.keepDigest (h : Changes m heap)
    (first : Core.ScriptRange m hashResult (hashResult + 32) (sha256 bytes)) :
    Core.ScriptRange heap hashResult (hashResult + 32) (sha256 bytes) := by
  apply first.after
  intro j hj
  have bound : j < 32 := hj.trans_le (sha256_length bytes).le
  have low : DisjointRead 0x7000 (hashFrame.toNat - 0x7000) hashResult 32 := away (by decide)
  have high : DisjointRead context 104 hashResult 32 := away (by decide)
  have same := h _ _ (low.field j 1 (by omega)) (high.field j 1 (by omega))
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
