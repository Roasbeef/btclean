import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxSequence

/-!
  # Recognizing the lax SEQUENCE before the two INTEGERs

  Checked claims:
  * The linked RV64 branches implement the independent reader including both short inputs.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

/-- After the initial tag, the parser either fails at the measured end or
tests the high bit of the length byte and skips the complete length field. -/
theorem skip (image : Linked m) (held : PairHeld r q) (total : q 8 = word n) (zero : q 10 = 0)
    (data : Input m n 1 xs) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 134, q, m⟩
      (Sequence r m n (Der.skipSequenceLength xs)) := by
  obtain ⟨mapped, ex⟩ := image
  rv_window mapped ex
  cases xs with
  | nil =>
    have eq : n = 1 := data.whole.symm
    rw [total, eq, ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, held.1, zero, rfl⟩
  | cons b tail =>
    have neq : ¬(word n == 1) = true := fun e => data.live
      (beq_iff_eq.mpr (beq_iff_eq.mp e).symm)
    rw [total, ite_eq_right neq]
    rv_window mapped ex
    have byte : readLE m (signatureBuffer + 1) 1 = word b.toNat := data.bytes.opcode
    rw [held.2.1, byte]
    refine ⟨data.access, ?_⟩
    by_cases small : b.toNat < 0x80
    · rw [ite_eq_right (Short.nonnegative small), Der.skipSequenceLength, ite_eq_left small]
      exact ⟨_, .refl, rfl, ⟨held, total, zero, trivial⟩, rfl, 2, rfl, data.next⟩
    rw [ite_eq_left (negative (tag := b) (by omega))]
    exact extended ⟨mapped, ex⟩ ⟨held, total, zero, trivial⟩ data.next rfl (by omega)

/-- The outer tag is mandatory, even when the length itself would be empty. -/
def contents : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest => if b = 0x30 then Der.skipSequenceLength rest else none

/-- The resumed parser reaches failure or the first INTEGER with the same suffix. -/
theorem sequence (image : Linked m) (held : PairHeld r q) (total : q 8 = word n)
    (data : Input m n 0 xs) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 82, q, m⟩
      (Sequence r m n (contents xs)) := by
  obtain ⟨t, path, tested⟩ := head image held total data
  cases xs with
  | nil => exact ⟨t, path, tested⟩
  | cons b tail =>
    by_cases ok : b = 0x30
    · subst b
      rw [ite_eq_left (by rfl)] at tested
      obtain ⟨pc, live, count, zero, mem⟩ := tested
      obtain ⟨u, steps, post⟩ := skip image live count zero data.next
      rw [← pc, ← mem] at steps
      exact ⟨u, path.trans steps, post⟩
    rw [ite_eq_right (by simpa using ok)] at tested
    rw [contents, ite_eq_right ok]
    exact ⟨t, path, tested⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
