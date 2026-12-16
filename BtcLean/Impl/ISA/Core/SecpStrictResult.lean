import BtcLean.Impl.ISA.Core.SecpStrictFields
import BtcLean.Impl.ISA.Core.SecpReadback

/-!
  # Compact fields after a strict DER parse

  A field wider than the compact slot and a 32-byte scalar above
  the maximum both clear the pair. A zero scalar alone passes the
  compact range test independently of ECDSA verification.

  Checked claims:
  * The final compact fields are bounded and determine the original
    lax DER parse and verification test.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- A failed range check clears both fields. Either significant
payload is retained exactly when both values fit the group order. -/
def keptDigits (a b : List UInt8) : List UInt8 :=
  if natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder then a else []

variable {body a b : List UInt8} {p q : Nat}

/-- The retained digits fit the compact request even when the
original payload exceeded 32 significant bytes. -/
theorem StrictPart.kept_width (h : StrictPart a p) (b : List UInt8) :
    (keptDigits a b).length ≤ 32 := by
  unfold keptDigits
  split
  · rename_i fits
    exact Nat.le_of_not_gt (fun wide => (h.long wide).not_gt fits.1)
  decide

/-- The final compact field denotes an in-range scalar. Zero is
allowed at this parser boundary. -/
theorem retained_bound (a b : List UInt8) :
    natOfBytes (compactField (keptDigits a b)) < groupOrder := by
  rw [compactField_value, keptDigits]
  split
  · exact (by assumption : natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder).1
  decide

/-- Both final fields are ordinary compact words suitable for the
common normalization and verification readback. -/
theorem StrictFields.compactPair (h : StrictFields body a b p q) :
    Pair32 (compactBody (keptDigits a b) (keptDigits b a))
      (compactField (keptDigits a b)) (compactField (keptDigits b a)) :=
  ⟨compactField_length (h.left.kept_width b),
    compactField_length (h.right.kept_width a), rfl⟩

/-- Lax parsing of the original strict encoding yields the two
retained scalars, including both zero values on overflow. -/
theorem StrictFields.parse (h : StrictFields body a b p q) :
    Der.parseLax body = some (natOfBytes (compactField (keptDigits a b)),
      natOfBytes (compactField (keptDigits b a))) := by
  rw [Der.parseLax_of_strictParts h.parts, compactField_value, compactField_value]
  simp only [Der.laxValues, Der.laxScalar_eq, shortContent_value, keptDigits]
  by_cases x : natOfBytes a < groupOrder <;>
    by_cases y : natOfBytes b < groupOrder <;> simp [x, y] <;> rfl

/-- The independent lax parser assigns the same scalars to the
original DER and the synthetic pair of final compact fields. -/
theorem StrictFields.sameParse (h : StrictFields body a b p q) :
    Der.parseLax body = Der.parseLax (compactBody (keptDigits a b) (keptDigits b a)) :=
  h.parse.trans (h.compactPair.scalars (retained_bound a b) (retained_bound b a)).symm

/-- The verifier on the original DER observes exactly the retained
pair, including a cleared pair after an overflow. -/
theorem StrictFields.sameTest (h : StrictFields body a b p q) (key digest : List UInt8) :
    Ecdsa.verifyEncoded false key body digest =
      Ecdsa.verifyEncoded false key (compactBody (keptDigits a b) (keptDigits b a)) digest := by
  simp only [Ecdsa.verifyEncoded, Bool.false_and, h.sameParse]

/-- A cleared pair requires exactly the bytes supplied by the
all-zero compact request. -/
theorem empty_fields :
    compactField [] ++ compactField [] = zero := by decide +kernel

/-- Either out-of-range scalar clears both fields together. -/
theorem reset_digits (h : ¬(natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder)) :
    keptDigits a b = [] ∧ keptDigits b a = [] := by
  rw [keptDigits, ite_eq_right h, keptDigits, ite_eq_right (fun k => h k.symm)]
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.Core.SecpParse
