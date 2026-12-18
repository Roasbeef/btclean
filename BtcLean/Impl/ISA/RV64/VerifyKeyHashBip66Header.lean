import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Lengths

/-!
  # The RV64 strict signature header

  A single unsigned branch handles both size limits. The first
  two byte loads are legal only on the in-range branch. All
  subsequent checks operate on the same original vector.

  Checked claims:
  * The branches select the two independent size limits.
  * The checked header and remaining tests implement the independent predicate.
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

/-- The checked header requires the sequence tag and a total
excluding that tag, its length byte and the hash method. -/
def headerOk (xs : List UInt8) : Bool :=
  if octet xs 0 ≠ 48 then false
  else if octet xs 1 ≠ xs.length - 3 then false
  else lengthsOk xs

/-- The independent encoder test is the two size tests followed
by these header, length, sign and padding tests on the same bytes. -/
theorem rule (xs : List UInt8) :
    Der.isValidSignatureEncoding xs =
      if xs.length < 9 then false else if xs.length > 73 then false else headerOk xs :=
  rfl

/-- On an admitted size, a malformed tag or inconsistent outer
length reaches zero. The remaining checks use both INTEGERs. -/
theorem header (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (len : q 11 = word xs.length) (zero : q 10 = 0)
    (large : 9 ≤ xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 36, q, m⟩
      (Decision r m (headerOk xs)) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨admit, tag⟩ := data 0 (by omega)
  rw [show p + word 0 = p from BitVec.add_zero _] at admit tag
  rv_window mapped ex
  rw [ptr, tag]
  refine ⟨admit, ?_⟩
  unfold headerOk
  by_cases wrong : octet xs 0 ≠ 48
  · have ne : ¬(word (octet xs 0) == 48) = true := by
      have := octet_lt xs 0
      intro h
      have t := congrArg BitVec.toNat (beq_iff_eq.mp h)
      simp [word] at t
      omega
    rw [ite_eq_right ne, ite_eq_left wrong]
    exact ⟨_, .refl, rfl, live, zero, rfl⟩
  rw [not_ne_iff.mp wrong, ite_eq_left (by decide), ite_eq_right (by decide)]
  obtain ⟨pass, count⟩ := data 1 (by omega)
  change readLE m (p + 1) 1 = _ at count
  have minus : word xs.length + -3 = word (xs.length - 3) := by
    rw [← BitVec.sub_eq_add_neg, BitVec.sub_eq_iff_eq_add]
    change word xs.length = word (xs.length - 3) + word 3
    simp only [word, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega : 3 ≤ xs.length)]
  rv_window mapped ex
  rw [ptr, count, len, minus]
  refine ⟨pass, ?_⟩
  by_cases bad : octet xs 1 ≠ xs.length - 3
  · have ne : (word (octet xs 1) != word (xs.length - 3)) = true := by
      have := octet_lt xs 1
      simp [bne_iff_ne, ← BitVec.toNat_inj, word]
      omega
    rw [ite_eq_left ne, ite_eq_left bad]
    exact ⟨_, .refl, rfl, live, zero, rfl⟩
  rw [ite_eq_right (by rw [not_ne_iff.mp bad]; simp), ite_eq_right bad]
  exact lengths ⟨mapped, ex⟩ live data ptr len zero large small

/-- Subtracting nine and comparing unsigned against 64 selects
the exact closed interval from nine through 73 bytes. -/
theorem sizeTest (bound : i < 2 ^ 31) :
    (64 : Word).toNat < (word i + -9).toNat ↔ i < 9 ∨ 73 < i := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  change 64 < (i + 18446744073709551607) % 2 ^ 64 ↔ _
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
