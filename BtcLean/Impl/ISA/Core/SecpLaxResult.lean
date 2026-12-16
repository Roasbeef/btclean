import BtcLean.Impl.ISA.Core.SecpLaxFields
import BtcLean.Impl.ISA.Core.SecpStrictResult

/-!
  # The two compact fields after lax parsing

  Retain the significant bytes of both scalars or clear the
  pair when either one overflows. Leading zeros, long lengths
  and trailing bytes are handled by the original parse.

  Checked claims:
  * Both retained fields fit the compact parser.
  * The original bytes and the resulting compact pair give the same ECDSA test.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

variable {body a b : List UInt8} {p q : Nat}

/-- Removing all initial zeros before retaining a scalar bounds
the retained length by the size of the compact slot. -/
theorem kept_width_of_head (head : a.head? ≠ some 0) (b : List UInt8) :
    (keptDigits a b).length ≤ 32 := by
  by_cases empty : a = []
  · unfold keptDigits
    split <;> simp [empty]
  have part : StrictPart a 0 := ⟨by decide, by simpa using List.length_pos_of_ne_nil empty, head⟩
  exact part.kept_width b

/-- Both final fields are ordinary compact words suitable for the
common normalization and verification readback. -/
theorem LaxFields.compactPair (h : LaxFields body a b p q) :
    Pair32 (compactBody (keptDigits a b) (keptDigits b a))
      (compactField (keptDigits a b)) (compactField (keptDigits b a)) :=
  ⟨compactField_length (kept_width_of_head h.left b),
    compactField_length (kept_width_of_head h.right a), rfl⟩

/-- Lax parsing of the original lax encoding yields the two
retained scalars, including both zero values on overflow. -/
theorem LaxFields.parse (h : LaxFields body a b p q) :
    Der.parseLax body = some (natOfBytes (compactField (keptDigits a b)),
      natOfBytes (compactField (keptDigits b a))) := by
  rw [h.values, compactField_value, compactField_value]
  simp only [Der.laxValues, Der.laxScalar_eq, shortContent_value, keptDigits]
  by_cases x : natOfBytes a < groupOrder <;>
    by_cases y : natOfBytes b < groupOrder <;> simp [x, y] <;> rfl

/-- The independent lax parser assigns the same scalars to the
original DER and the synthetic pair of final compact fields. -/
theorem LaxFields.sameParse (h : LaxFields body a b p q) :
    Der.parseLax body = Der.parseLax (compactBody (keptDigits a b) (keptDigits b a)) :=
  h.parse.trans (h.compactPair.scalars (retained_bound a b) (retained_bound b a)).symm

/-- The verifier on the original DER observes exactly the retained
pair, including a cleared pair after an overflow. -/
theorem LaxFields.sameTest (h : LaxFields body a b p q) (key digest : List UInt8) :
    Ecdsa.verifyEncoded false key body digest =
      Ecdsa.verifyEncoded false key (compactBody (keptDigits a b) (keptDigits b a)) digest := by
  simp only [Ecdsa.verifyEncoded, Bool.false_and, h.sameParse]

end BtcLean.Impl.ISA.Core.SecpParse
