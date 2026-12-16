import BtcLean.Impl.ISA.RV64.VerifyKeyHashEncodingSite

/-!
  # RV64 encoding checks preserve the script and vector arguments

  Both encoding helpers run inside the retired scanner frame. The
  same preservation rule recovers the script and original vectors
  after either helper and after the ECDSA prologue.

  Checked claims:
  * CodeMemory.after transports all operands across a bounded nested call.
  * CodeMemory.header reads the first vector after the initial two spills.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A nested helper may use the retired scanner frame without
altering the original vectors or the exact script code. -/
theorem CodeMemory.after (h : CodeMemory hash signature key ptr address array r m)
    (frame : Framed m heap deleteScratch 336) (size : hash.length = 20) :
    CodeMemory hash signature key ptr address array r heap := by
  have same : DeleteFrame m heap := fun _ _ gap _ => frame _ _ gap
  have limit : (Spend.keyHashCode hash signature).length ≤ 25 := by
    rw [Spend.keyHashCode_length size]
    split <;> decide
  have image : ImageAt hash heap := by
    intro p hp
    have gap : DisjointRead deleteScratch 336 p 1 := by
      apply away
      have low : deleteScratch.toNat = 29728 := rfl
      unfold staticByte at hp
      omega
    simpa [word] using
      (frame.byte gap (by decide : 0 < 1)).trans (by simpa [word] using h.image p hp)
  have apart : DisjointRead deleteScratch 336 (lockAt 0) 25 := away (by decide)
  exact ⟨same.saved h.saved, (frame _ _ (away (by decide))).trans h.guard,
    (frame _ _ (away (by decide))).trans h.version,
    (frame _ _ (away (by decide))).trans h.length,
    h.code.after fun _ hi => frame.byte apart (hi.trans_le limit), same.store h.store, image⟩

/-- The array ownership in the caller supplies the two aligned
signature-vector loads even after the initial prologue spills. -/
theorem CodeMemory.header (h : CodeMemory hash signature key ptr address array r m)
    (frame : Framed m heap deleteScratch 336) :
    SignatureHeader heap array ptr signature.length :=
  signatureHeader (DeleteFrame.store (fun _ _ gap _ => frame _ _ gap) h.store)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
