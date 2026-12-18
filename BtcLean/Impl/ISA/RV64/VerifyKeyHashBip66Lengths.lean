import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66First

/-!
  # The two RV64 length checks in strict DER

  The original first length determines where to read the second
  length. Both bytes are unsigned. The word sum has to include
  the method byte at the end of the signature.

  Checked claims:
  * The cursor bound precedes the second read.
  * The two measured lengths and seven bytes account for the whole vector.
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

/-- The measured total includes the two INTEGER fields, six
framing bytes and one final method byte. -/
def totalOk (xs : List UInt8) (a b : Nat) : Bool :=
  if a + b + 7 ≠ xs.length then false else fieldsOk xs a b

/-- The length loaded from the original second header and the
retained first length must account for the entire vector. -/
theorem total (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (len : q 11 = word xs.length) (atS : q 13 = word (5 + a))
    (first : q 12 = word a) (count : q 28 = word a) (zero : q 10 = 0)
    (inside : 5 + a < xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 94, q, m⟩
      (Decision r m (totalOk xs a (octet xs (5 + a)))) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨available, seen⟩ := data _ inside
  have seven : ((word a + 7).truncate 32).signExtend 64 = word (a + 7) :=
    plusWord (i := a) (j := 7) (by omega)
  have short := octet_lt xs (5 + a)
  have sum : octet xs (5 + a) + (a + 7) = a + octet xs (5 + a) + 7 := by omega
  rv_window mapped ex
  rw [ptr, atS, BitVec.add_comm (word (5 + a)), seen, count, seven, len,
    plusWord (by omega), lowWord (by omega), sum]
  refine ⟨available, ?_⟩
  unfold totalOk
  by_cases bad : a + octet xs (5 + a) + 7 ≠ xs.length
  · have ne : (word xs.length != word (a + octet xs (5 + a) + 7)) = true := by
      simp [bne_iff_ne, ← BitVec.toNat_inj, word]
      omega
    rw [ite_eq_left ne, ite_eq_left bad]
    exact ⟨_, .refl, rfl, live, zero, rfl⟩
  have eq := not_ne_iff.mp bad
  rw [ite_eq_right (by rw [eq]; simp), ite_eq_right bad]
  refine fields ⟨mapped, ex⟩ ?_ data ?_ rfl rfl ?_ ?_ ?_ eq small
  · exact live
  · exact ptr
  · exact first
  · exact count
  exact zero

/-- The second length byte must be inside the signature. -/
def lengthsOk (xs : List UInt8) : Bool :=
  let a := octet xs 3
  if 5 + a ≥ xs.length then false else totalOk xs a (octet xs (5 + a))

/-- The unsigned RV64 bound check guards the second length read
using the value originally loaded at offset three. -/
theorem lengths (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (len : q 11 = word xs.length) (zero : q 10 = 0)
    (large : 9 ≤ xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 76, q, m⟩
      (Decision r m (lengthsOk xs)) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨available, seen⟩ := data 3 (by omega)
  have byte := octet_lt xs 3
  have five : ((word (octet xs 3) + 5).truncate 32).signExtend 64 = word (5 + octet xs 3) := by
    rw [Nat.add_comm 5]
    exact plusWord (i := octet xs 3) (j := 5) (by omega)
  have bound : (word (5 + octet xs 3)).toNat = 5 + octet xs 3 := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size : (word xs.length).toNat = xs.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change readLE m (p + 3) 1 = _ at seen
  rv_window mapped ex
  rw [ptr, seen, five, lowWord (by omega), len, bound, size]
  refine ⟨available, ?_⟩
  unfold lengthsOk
  dsimp only
  by_cases bad : 5 + octet xs 3 ≥ xs.length
  · rw [ite_eq_left (decide_eq_true bad), ite_eq_left bad]
    exact ⟨_, .refl, rfl, live, zero, rfl⟩
  rw [ite_eq_right (by simpa only [decide_eq_true_eq] using bad), ite_eq_right bad]
  refine total ⟨mapped, ex⟩ ?_ data ?_ ?_ rfl rfl rfl ?_ (by omega) small
  · exact live
  · exact ptr
  · exact len
  exact zero

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
