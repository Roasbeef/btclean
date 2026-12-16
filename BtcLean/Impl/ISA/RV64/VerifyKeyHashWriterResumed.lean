import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterResultArea

/-!
  # The RV64 checker resumes in the actual returned memory

  The result projection separates the digest update from the
  nested calls' private writes. Restoring the private writes
  preserves every location the checker needs. The digest read
  comes from the full execution's return pointer.

  Checked claims:
  * The live checker fields and shortened signature survive the nested stack.
  * The actual state at +316 supplies all three verifier operands.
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
variable {hash signature key : List UInt8} {ptr address array : Word}
  {method : UInt8} {digest : Hash256} {a b c x y z out : State}
open Core.SequencePool (signatureBuffer headers payload)


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All caller data and the local key survive arbitrary writes
below the checker's own stack pointer. -/
theorem checkerAfter (old : CheckerMemory hash signature key ptr address array r q m)
    (frame : PubWrites m heap) (size : hash.length = 20) (shape : Spend.HasKeyShape key) :
    CheckerMemory hash signature key ptr address array r q heap := by
  have limit : key.length ≤ 65 := by have := keyCopyLength shape; omega
  have low : DisjointRead 0x7000 (deleteFrame.toNat - 0x7000) checkedKey 65 := away (by decide)
  exact ⟨frame.saved old.saved, frame.inputs old.inputs size,
    old.bytes.after fun _ hi => Framed.byte frame low (hi.trans_le limit)⟩

/-- After the checked ordinary return, the caller reads the
preserved key, shortened signature and actual result bytes. -/
theorem MessagePost.resume (h : MessagePost t u digest)
    (call : AtSignatureHash hash signature key ptr address array r q method s t)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key) (bound : signature.length ≤ 520) :
    CheckerResumed hash signature key ptr address array r q digest u := by
  obtain ⟨post, change⟩ := h.project
  have resumed := post.resume call size shape bound
  refine ⟨h.pc, resumed.live, checkerAfter resumed.memory change size shape,
    resumed.locals, ?_, h.result, h.digest⟩
  have current := resumed.shorter
  rw [resumed.locals.2.1] at current
  rw [show u.regs 9 = deleteFrame + 8 from resumed.locals.2.1]
  exact change.shorter bound current

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
