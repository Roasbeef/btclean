import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66FirstPadding

/-!
  # The first INTEGER in the RV64 strict checker

  After comparing the total with both length bytes, the helper
  checks the first tag, a nonempty length and the sign bit.

  Checked claims:
  * The checked loads use the tag and sign bytes at offsets two and four.
  * The two measured lengths select the remaining encoding checks.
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

/-- The first INTEGER tag and length are checked before the
two minimal-encoding tests on its payload. -/
def fieldsOk (xs : List UInt8) (a b : Nat) : Bool :=
  if octet xs 2 ≠ 2 then false
  else if a = 0 then false
  else if 128 ≤ octet xs 4 then false
  else firstPaddingOk xs a b

/-- The first sign test rejects a negative byte. Otherwise the
same unsigned load determines whether padding needs another read. -/
theorem firstSign (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (offset : q 6 = word (a + 7)) (len : q 16 = word b)
    (first : q 12 = word a) (count : q 28 = word a) (zero : q 10 = 0)
    (pos : a ≠ 0) (total : a + b + 7 = xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 132, q, m⟩
      (Decision r m (if 128 ≤ octet xs 4 then false else firstPaddingOk xs a b)) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨available, seen⟩ := data 4 (by omega)
  change readLE m (p + 4) 1 = _ at seen
  rv_window mapped ex
  rw [ptr, seen]
  refine ⟨available, ?_⟩
  rw [negative (octet_lt _ _)]
  by_cases bad : 128 ≤ octet xs 4
  · rw [ite_eq_left (decide_eq_true bad), ite_eq_left bad]
    exact ⟨_, .refl, rfl, live, zero, rfl⟩
  rw [ite_eq_right (by simpa only [decide_eq_true_eq] using bad), ite_eq_right bad]
  refine firstPadding ⟨mapped, ex⟩ ?_ data ?_ ?_ ?_ ?_ ?_ rfl ?_ pos total small
  · exact live
  · exact ptr
  · exact offset
  · exact len
  · exact first
  · exact count
  exact zero

/-- The two INTEGER tags, nonempty lengths, signs and padding
determine the result once the measured total has been checked. -/
theorem fields (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (offset : q 6 = word (a + 7)) (len : q 16 = word b)
    (first : q 12 = word a) (count : q 28 = word a) (zero : q 10 = 0)
    (total : a + b + 7 = xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 118, q, m⟩
      (Decision r m (fieldsOk xs a b)) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨available, seen⟩ := data 2 (by omega)
  change readLE m (p + 2) 1 = _ at seen
  rv_window mapped ex
  rw [ptr, seen]
  refine ⟨available, ?_⟩
  unfold fieldsOk
  by_cases tag : octet xs 2 ≠ 2
  · have bad : (word (octet xs 2) != 2) = true := by
      have := octet_lt xs 2
      simp [bne_iff_ne, ← BitVec.toNat_inj, word]
      omega
    rw [ite_eq_left bad, ite_eq_left tag]
    exact ⟨_, .refl, rfl, live, zero, rfl⟩
  rw [not_ne_iff.mp tag, ite_eq_right (by decide), ite_eq_right (by decide)]
  rv_window mapped ex
  rw [count]
  by_cases pos : a = 0
  · subst a
    rw [ite_eq_left (by decide), ite_eq_left rfl]
    exact ⟨_, .refl, rfl, live, zero, rfl⟩
  have ne : ¬(word a == 0) = true := by
    intro h
    have t := congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp [word] at t
    omega
  rw [ite_eq_right ne, ite_eq_right pos]
  exact firstSign ⟨mapped, ex⟩ live data ptr offset len first count zero pos total small

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
