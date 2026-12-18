import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Arithmetic

/-!
  # The RV64 final padding decision

  A leading zero needs a high bit in the following byte. The
  checked right shift puts that bit in the return register.

  Checked claims:
  * The last load is in bounds and determines the returned bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}

/-- The last branch can inspect the second byte only when a
multi-byte second INTEGER starts with zero. Its next byte's
high bit is then the signature-encoding result. -/
theorem lastByte (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (offset : q 6 = word (a + 7))
    (inside : a + 7 < xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 224, q, m⟩
      (Decision r m (decide (128 ≤ octet xs (a + 7)))) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨available, seen⟩ := data _ inside
  rv_window mapped ex
  rw [ptr, offset, lowWord (by omega), seen]
  refine ⟨available, ?_⟩
  rw [highBit (octet_lt _ _)]
  refine ⟨_, .refl, rfl, live, ?_, rfl⟩
  simp only [decide_eq_true_eq, ← Nat.not_lt, ite_not]
  split <;> rfl

/-- The second INTEGER needs a padding byte exactly when its next
byte would otherwise look negative. -/
def paddingOk (xs : List UInt8) (a b : Nat) : Bool :=
  if b > 1 ∧ octet xs (a + 6) = 0 ∧ octet xs (a + 7) < 128 then false else true

/-- A one-byte second INTEGER and a nonzero first byte both
skip the final read. Only the remaining case reads another byte. -/
theorem padding (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (offset : q 6 = word (a + 7)) (len : q 16 = word b)
    (head : q 13 = word (octet xs (a + 6))) (pos : b ≠ 0)
    (total : a + b + 7 = xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 216, q, m⟩
      (Decision r m (paddingOk xs a b)) := by
  obtain ⟨mapped, ex⟩ := image
  rv_window mapped ex
  rw [len]
  by_cases one : b = 1
  · subst b
    rw [ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, live, rfl, rfl⟩
  have ne : ¬(word b == 1) = true := by
    intro h
    have t := congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp [word] at t
    omega
  rw [ite_eq_right ne]
  rv_window mapped ex
  rw [head]
  have wide : b > 1 := by omega
  by_cases zero : octet xs (a + 6) = 0
  · rw [zero, ite_eq_right (by decide)]
    have eq : paddingOk xs a b = decide (128 ≤ octet xs (a + 7)) := by
      by_cases h : octet xs (a + 7) < 128
      · simp [paddingOk, wide, zero, h, Nat.not_le_of_gt h]
      simp [paddingOk, wide, zero, h, Nat.le_of_not_gt h]
    rw [eq]
    exact lastByte ⟨mapped, ex⟩ live data ptr offset (by omega) small
  have different : (word (octet xs (a + 6)) != 0) = true := by
    have := octet_lt xs (a + 6)
    simp [bne_iff_ne, ← BitVec.toNat_inj, word]
    omega
  rw [ite_eq_left different, paddingOk, ite_eq_right (fun h => zero h.2.1)]
  exact ⟨_, .refl, rfl, live, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
