import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterHashReach
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyResume
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubResult

/-!
  # Separating the RV64 hash result from private stack changes

  Only the 32 result bytes are new data for the checker. A memory
  projection lets the checker's existing result lemmas account for
  those bytes separately from any changes below its stack pointer.
  The actual execution always ends in the full returned memory.

  Checked claims:
  * The projection has the original memory outside the result.
  * The actual returned memory differs from the projection only in private stack.
  * The caller sees the same digest in both memories.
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


/-- Keep the original caller memory except for the 32 bytes of
the digest copied from the actual returned memory. -/
def resultOnly (m heap : Memory) : Memory :=
  fun p => if (p - hashResult).toNat < 32 then heap p else m p

/-- Only the 32-byte result can differ from the original caller. -/
theorem resultOnly_frame (m heap : Memory) : Framed m (resultOnly m heap) hashResult 32 := by
  intro a n gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => gap j (by omega))]
    simp only [resultOnly, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

/-- Every read outside private stack already agrees with the actual
returned memory after retaining just the digest. -/
theorem ResultWrites.privateStack (h : ResultWrites m heap) :
    PubWrites (resultOnly m heap) heap := by
  intro a n low
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => low j (by omega))]
    by_cases inside : (a + BitVec.ofNat 64 n - hashResult).toNat < 32
    · simp only [resultOnly, ite_eq_left inside]
    have high : DisjointRead hashResult 32 (a + BitVec.ofNat 64 n) 1 := by
      intro j hj
      simpa [show j = 0 by omega] using (Nat.le_of_not_lt inside)
    have same := h _ _ (low.field n 1 (by omega)) high
    rw [readByte, readByte] at same
    simp only [resultOnly, ite_eq_right inside, same]

/-- The checker can reason about the returned digest using the
narrow result projection. The separately proved frame accounts
for every additional scratch byte of the actual return. -/
theorem MessagePost.project (h : MessagePost s t digest) :
    let view : State := { t with mem := resultOnly s.mem t.mem }
    HashPost s view digest ∧ PubWrites view.mem t.mem := by
  intro view
  refine ⟨⟨h.pc, h.restored, h.result, fun a n _ high => resultOnly_frame _ _ a n high,
    h.bytes.after ?_⟩, h.frame.privateStack⟩
  intro i hi
  have width : digest.bytes.length = 32 := digest.2
  have index : (word i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have inside : (hashResult + word i - hashResult).toNat < 32 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, index]
    omega
  exact ite_eq_left inside

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
