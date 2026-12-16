import BtcLean.Impl.ISA.Core.SecpLaxInteger

/-!
  # Exact bytes of a successful lax DER parse

  A successful parse accounts for both length fields and the
  ignored sequence bytes. Recover both integers before erasing
  any padding or unconsumed suffix.

  Checked claims:
  * Every success supplies a complete layout with both significant parts.
  * The layout determines the independent parse result.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- A successful lax parse records every consumed length and padding
byte. Significant parts and the unconsumed suffix may all be empty. -/
structure LaxFields (body a b : List UInt8) (p q : Nat) : Prop where
  /-- No leading zero remains in the first significant part. -/
  left : a.head? ≠ some 0
  /-- No leading zero remains in the second significant part. -/
  right : b.head? ≠ some 0
  /-- The original bytes carry exactly these two payloads and the stated suffix. -/
  layout : ∃ seq lr ls rest, SequenceLength seq ∧
    IntegerLength lr (shortContent a p).length ∧
    IntegerLength ls (shortContent b q).length ∧
    body = [0x30] ++ seq ++ [2] ++ lr ++ shortContent a p ++ [2] ++ ls ++ shortContent b q ++ rest

variable {body a b : List UInt8} {p q r s : Nat}

/-- Every successful parse determines two significant parts and
their exact padding, without any minimality or scalar range premise. -/
theorem laxFields_of_parse (h : Der.parseLax body = some (r, s)) :
    ∃ a b p q, LaxFields body a b p q := by
  cases body with
  | nil => contradiction
  | cons tag bytes =>
    rw [Der.parseLax] at h
    split at h
    · subst tag
      cases seq : Der.skipSequenceLength bytes with
      | none => rw [seq] at h; cases h
      | some starting =>
        rw [seq] at h
        cases first : Der.readInteger starting with
        | none => simp [first] at h
        | some pair =>
          obtain ⟨xs, after⟩ := pair
          simp only [first] at h
          cases second : Der.readInteger after with
          | none => simp [second] at h
          | some pair =>
            obtain ⟨ys, rest⟩ := pair
            obtain ⟨prefixBytes, skip, original⟩ := sequenceLength_of_skip seq
            obtain ⟨lr, left, start⟩ := integer_of_read first
            obtain ⟨ls, right, follow⟩ := integer_of_read second
            obtain ⟨a, p, padA, ah, _⟩ := splitLaxDigits xs
            obtain ⟨b, q, padB, bh, _⟩ := splitLaxDigits ys
            subst xs ys
            refine ⟨a, b, p, q, ah, bh, prefixBytes, lr, ls, rest, skip, left, right, ?_⟩
            rw [original, start, follow]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
    cases h

/-- The two recovered payloads give the exact independent parse.
The sequence length value and trailing data do not enter the scalars. -/
theorem LaxFields.values (h : LaxFields body a b p q) :
    Der.parseLax body = some (Der.laxValues (shortContent a p) (shortContent b q)) := by
  obtain ⟨seq, lr, ls, rest, skip, left, right, eq⟩ := h.layout
  let suffixBytes := [2] ++ ls ++ shortContent b q ++ rest
  have bytes : body = 0x30 :: (seq ++ ([2] ++ lr ++ shortContent a p ++ suffixBytes)) := by
    rw [eq]
    simp only [suffixBytes, List.append_assoc, List.cons_append, List.nil_append]
  rw [bytes, Der.parseLax, ite_eq_left rfl, skip.skip]
  dsimp only
  rw [left.integer]
  dsimp only [suffixBytes]
  rw [right.integer]

end BtcLean.Impl.ISA.Core.SecpParse
