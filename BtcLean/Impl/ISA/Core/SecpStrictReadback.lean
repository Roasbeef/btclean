import BtcLean.Impl.ISA.Core.SecpStrictResult

/-!
  # Strict DER and responses on the final compact bytes

  Both direct compact success and an explicit reset lead to a
  compact reply on the retained fields. The caller must establish
  that reply and the subsequent operand identities.

  Checked claims:
  * The independent signature test and service result agree. A zero
    or out-of-range scalar forces rejection.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {key body a b keyBytes compact normal digest : List UInt8}
  {point : Point} {p q x y r s status code : Nat}

/-- The measured responses on the retained compact state determine
verification on the original strict encoding, with no scalar premise. -/
theorem Faithful.composedStrict (rep : Faithful encode sig)
    (pair : StrictFields body a b p q) (pub : KeyResult encode key 1 keyBytes)
    (parsed : CompactResult sig
      (compactField (keptDigits a b) ++ compactField (keptDigits b a)) 1 compact)
    (normalize : NormalizeResult sig x y compact status normal)
    (verified : VerifyResult encode sig point r s keyBytes normal digest code) :
    code = if Ecdsa.verifyEncoded false key body digest then 1 else 0 := by
  rw [pair.sameTest]
  exact rep.composed pair.compactPair pub parsed normalize verified

private theorem cleared (bad : ¬(0 < natOfBytes a ∧ natOfBytes a < groupOrder ∧
      0 < natOfBytes b ∧ natOfBytes b < groupOrder)) :
    natOfBytes (keptDigits a b) = 0 ∨ natOfBytes (keptDigits b a) = 0 := by
  by_cases both : natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder
  · rw [keptDigits, keptDigits, ite_eq_left both, ite_eq_left both.symm]
    omega
  rw [(reset_digits both).1]
  exact Or.inl rfl

/-- Both zero values and overflowing values force independent ECDSA
rejection for every key and digest after the strict framing check. -/
theorem StrictFields.reject (pair : StrictFields body a b p q)
    (bad : ¬(0 < natOfBytes a ∧ natOfBytes a < groupOrder ∧
      0 < natOfBytes b ∧ natOfBytes b < groupOrder)) (key digest : List UInt8) :
    Ecdsa.verifyEncoded false key body digest = false := by
  unfold Ecdsa.verifyEncoded
  split
  · cases parseSec1 key with
    | none => rfl
    | some point =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pair.parse,
        compactField_value, Ecdsa.verifyLowS]
      rcases cleared bad with zero | zero
      · rw [zero, Ecdsa.verify_eq_false_of_r_eq_zero]
      rw [zero, show Ecdsa.normalizeS 0 = 0 by decide, Ecdsa.verify_eq_false_of_s_eq_zero]
  rfl

/-- With matching replies and any zero or overflowing scalar,
the final verification response must carry status zero. -/
theorem Faithful.rejectedStrict (rep : Faithful encode sig)
    (pair : StrictFields body a b p q) (pub : KeyResult encode key 1 keyBytes)
    (parsed : CompactResult sig
      (compactField (keptDigits a b) ++ compactField (keptDigits b a)) 1 compact)
    (normalize : NormalizeResult sig x y compact status normal)
    (verified : VerifyResult encode sig point r s keyBytes normal digest code)
    (bad : ¬(0 < natOfBytes a ∧ natOfBytes a < groupOrder ∧
      0 < natOfBytes b ∧ natOfBytes b < groupOrder)) :
    code = 0 := by
  rw [rep.composedStrict pair pub parsed normalize verified, pair.reject bad]
  rfl

end BtcLean.Impl.ISA.Core.SecpParse
