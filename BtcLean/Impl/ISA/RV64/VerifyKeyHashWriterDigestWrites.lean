import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterReset

/-!
  # Memory used by the RV64 signing hash

  During finalization the receiver and the 32-byte result are
  writable. Callees may also use private stack below the caller.

  Checked claims:
  * The signing writes preserve every static caller byte.
  * All saved slots remain intact between the two passes.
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


/-- The routine and nested callees may change private stack below
their caller and the caller's 32-byte result area. -/
def ResultWrites (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead 0x7000 (deleteFrame.toNat - 0x7000) a n →
    DisjointRead hashResult 32 a n → readLE heap a n = readLE m a n

/-- Finalization writes only scratch, the active receiver and the
digest. The signing routine's own spills lie outside all three. -/
def DigestChanges (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead 0x7000 (hashFrame.toNat - 0x7000) a n →
    DisjointRead context 104 a n → DisjointRead hashResult 32 a n →
    readLE heap a n = readLE m a n

/-- The private stack and result may change without altering
the loaded code, transaction or other static data. -/
theorem ResultWrites.image [supplied : Core.CallerMemory (BitVec 64)]
    (h : ResultWrites m heap) (old : ScriptImage script m) : ScriptImage script heap := by
  intro p inside
  have low : (0x7000 : Word).toNat = 0x7000 := rfl
  have a : deleteFrame.toNat = 29840 := rfl
  have b : hashResult.toNat = 29872 := rfl
  have loc := inside
  unfold staticByte at loc
  have same := h p 1 (away (by omega)) (away (by omega))
  rw [readByte, readByte] at same
  have byte : heap p = m p := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  exact byte.trans (old p inside)

/-- The process guard remains outside the entire write set. -/
theorem ResultWrites.guard (h : ResultWrites m heap) (old : readLE m 0x6028 8 = 0xc0ffee) :
    readLE heap 0x6028 8 = 0xc0ffee :=
  (h _ _ (away (by decide)) (away (by decide))).trans old

/-- A receiver update without a result write stays in the allowed ranges. -/
theorem Changes.digest (h : Changes m heap) : DigestChanges m heap :=
  fun a n lo ctx _ => h a n lo ctx

/-- The finalization regions fit inside the caller's write set. -/
theorem DigestChanges.writes {prior : Memory} (h : DigestChanges m heap)
    (old : ResultWrites prior m) : ResultWrites prior heap := by
  intro a n low high
  exact (h a n (low.storeField 0 (hashFrame.toNat - 0x7000) (by decide))
    (low.storeField 944 104 (by decide)) high).trans (old a n low high)

/-- The guard, link and all saved arguments survive finalization. -/
theorem DigestChanges.saved (h : DigestChanges m heap) (old : HashSaved r m) :
    HashSaved r heap := by
  unfold DigestChanges at h
  simpa (disch := exact away (by decide)) only [HashSaved, h] using old

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
