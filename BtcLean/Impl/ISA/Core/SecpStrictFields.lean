import BtcLean.Impl.ISA.Core.SecpShortPair

/-!
  # Strict DER fields without a scalar-validity premise

  A strictly encoded INTEGER may still be zero or overflow the group
  order. Its sign byte and significant length decide the copy path.

  Checked claims:
  * Strict framing supplies both measured payloads, including empty
    significant fields, and every wider field is out of range.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- A strictly framed INTEGER has either zero or one sign byte and
a nonzero head when any significant bytes remain. The sole zero
encoding has length one and no significant bytes. -/
def StrictPart (a : List UInt8) (p : Nat) : Prop :=
  p ≤ 1 ∧ 0 < p + a.length ∧ a.head? ≠ some 0

/-- Strict framing determines both INTEGER payloads. Their significant
parts may be empty, wider than 32 bytes, or outside the group order. -/
structure StrictFields (body a b : List UInt8) (p q : Nat) : Prop where
  /-- Both original INTEGERs satisfy the independent encoding rules. -/
  strict : Der.isStrict body = true
  /-- The measured INTEGER payloads include the stated leading bytes. -/
  parts : Der.strictParts body = some (shortContent a p, shortContent b q)
  /-- The first sign byte count and significant part fit the first payload. -/
  left : StrictPart a p
  /-- The second sign byte count and significant part fit the second payload. -/
  right : StrictPart b q

variable {body a b : List UInt8} {p q : Nat}

private theorem splitMinimal (xs : List UInt8) (minimal : Der.minimalInteger xs = true) :
    ∃ a p, xs = shortContent a p ∧ StrictPart a p := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    by_cases z : x = 0
    · subst x
      refine ⟨xs, 1, rfl, by decide, by omega, ?_⟩
      cases xs with
      | nil => simp
      | cons y ys =>
        intro h
        have zero : y = 0 := Option.some.inj h
        subst y
        contradiction
    exact ⟨x :: xs, 0, rfl, by decide, by simp, by simpa using z⟩

/-- Every strict signature, including zero and overflowing values,
has a pair of significant fields and their sign-byte counts. -/
theorem strictFields_of_strict (strict : Der.isStrict body = true) :
    ∃ a b p q, StrictFields body a b p q := by
  cases h : Der.strictParts body with
  | none => simp [Der.isStrict, h] at strict
  | some pair =>
    obtain ⟨xs, ys⟩ := pair
    have valid := strict
    simp only [Der.isStrict, h, Bool.and_eq_true] at valid
    obtain ⟨a, p, rfl, ha⟩ := splitMinimal xs valid.1
    obtain ⟨b, q, rfl, hb⟩ := splitMinimal ys valid.2
    exact ⟨a, b, p, q, strict, h, ha, hb⟩

/-- The full strict sequence uses a short-form length. -/
theorem StrictFields.fit (h : StrictFields body a b p q) :
    4 + (p + a.length) + (q + b.length) < 128 := by
  obtain ⟨_, _, _, _, _, _, _, bound⟩ := Der.eq_of_strictParts_eq_some h.parts
  simp only [shortContent, List.length_append, List.length_replicate] at bound
  omega

/-- The short-form headers, sign bytes and significant digits
exhaust the exact input to the independent strict parser. -/
theorem StrictFields.bytes (h : StrictFields body a b p q) :
    body = shortBody a b p q := by
  obtain ⟨total, _, _, eq, l, r, value, _⟩ := Der.eq_of_strictParts_eq_some h.parts
  simp only [shortContent, List.length_append, List.length_replicate] at l r value
  have seq : UInt8.ofNat (4 + (p + a.length) + (q + b.length)) = total := by
    apply UInt8.toNat_inj.mp
    rw [shortByte h.fit]
    omega
  rw [eq, shortBody, seq, l, r, UInt8.ofNat_toNat, UInt8.ofNat_toNat,
    List.append_assoc, List.append_assoc]
  rfl

/-- The two headers and their payloads account for every DER byte. -/
theorem StrictFields.length (h : StrictFields body a b p q) :
    body.length = 6 + (p + a.length) + (q + b.length) := by
  rw [h.bytes]
  simp only [shortBody, shortContent, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- A nonzero leading digit beyond byte 32 already exceeds the group
order, independently of all lower digits. -/
theorem StrictPart.long (h : StrictPart a p) (wide : 32 < a.length) :
    groupOrder ≤ natOfBytes a := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    have ne : x ≠ 0 := by simpa using h.2.2
    have bound := Der.le_natOfBytes_cons ne xs
    rw [List.length_cons] at wide
    have large : 256 ^ 32 ≤ 256 ^ xs.length := Nat.pow_le_pow_right (by decide) (by omega)
    exact (show groupOrder ≤ 256 ^ 32 by decide).trans (large.trans bound)

end BtcLean.Impl.ISA.Core.SecpParse
