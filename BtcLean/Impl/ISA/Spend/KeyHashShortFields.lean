import BtcLean.Impl.ISA.Core.SecpShortPair
import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # The short-form domain covers every parseable strict signature

  A successful strict framing bounds the total size. Positivity
  and the group order bound come from the independent signature
  parser. Removing all leading zeros gives the significant bytes
  and the number of loop iterations needed by each binary.

  Checked claims:
  * An in-range short-form pair passes the independent parser.
  * Every strict signature accepted by that parser has such a pair.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Secp256k1 Core.SecpParse

variable {body a b : List UInt8} {p q : Nat}

private theorem positiveDigits (size : 0 < a.length) (head : a.head? ≠ some 0) :
    0 < natOfBytes a := by
  cases a with
  | nil => exact False.elim (Nat.lt_irrefl 0 size)
  | cons x xs =>
    have ne : x ≠ 0 := by simpa using head
    exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Der.le_natOfBytes_cons ne xs)

/-- Two nonzero significant parts below the group order pass the
independent signature parser for any measured leading zero counts. -/
theorem parsedShortFields (pair : ShortPair body a b p q)
    (lo : natOfBytes a < groupOrder) (hi : natOfBytes b < groupOrder) :
    signatureParses body = true := by
  rw [signatureParses, pair.scalars lo hi, compactField_value, compactField_value]
  exact decide_eq_true ⟨positiveDigits pair.left.1 pair.first, lo,
    positiveDigits pair.right.1 pair.second, hi⟩

private theorem splitZeros (bytes : List UInt8) :
    ∃ a p, bytes = shortContent a p ∧ a.head? ≠ some 0 := by
  induction bytes with
  | nil => exact ⟨[], 0, rfl, by simp⟩
  | cons x xs ih =>
    by_cases zero : x = 0
    · subst x
      obtain ⟨a, p, eq, head⟩ := ih
      refine ⟨a, p + 1, ?_, head⟩
      rw [eq, shortContent, shortContent, List.replicate_succ, List.cons_append]
    exact ⟨x :: xs, 0, rfl, by simpa using zero⟩

private theorem significant (bytes : List UInt8) (pos : 0 < natOfBytes bytes)
    (lt : natOfBytes bytes < groupOrder) :
    ∃ a p, bytes = shortContent a p ∧ (0 < a.length ∧ a.length ≤ 32) ∧
      a.head? ≠ some 0 ∧ natOfBytes a < groupOrder := by
  obtain ⟨a, p, rfl, head⟩ := splitZeros bytes
  rw [shortContent_value] at pos lt
  refine ⟨a, p, rfl, ?_, head, lt⟩
  cases a with
  | nil => exact False.elim (Nat.lt_irrefl 0 pos)
  | cons x xs =>
    have ne : x ≠ 0 := by simpa using head
    have bound := Der.le_natOfBytes_cons ne xs
    rw [List.length_cons]
    refine ⟨by omega, ?_⟩
    by_contra long
    have large : 256 ^ 32 ≤ 256 ^ xs.length := Nat.pow_le_pow_right (by decide) (by omega)
    have hn : groupOrder < 256 ^ 32 := by decide
    omega

private theorem validParts {xs ys : List UInt8} (parts : Der.strictParts body = some (xs, ys))
    (ok : signatureParses body = true) :
    0 < natOfBytes xs ∧ natOfBytes xs < groupOrder ∧
      0 < natOfBytes ys ∧ natOfBytes ys < groupOrder := by
  rw [signatureParses, Der.parseLax_of_strictParts parts, Der.laxValues, Der.laxScalar_eq,
    Der.laxScalar_eq] at ok
  split_ifs at ok <;> simp_all only [decide_eq_true_eq, Nat.lt_irrefl, false_and, and_true]

/-- A successful strict framing with valid scalars supplies both
short-form fields, their exact prefix counts and the two bounds. -/
theorem shortPair_of_parts {xs ys : List UInt8} (parts : Der.strictParts body = some (xs, ys))
    (ok : signatureParses body = true) :
    ∃ a b p q, ShortPair body a b p q ∧ natOfBytes a < groupOrder ∧
      natOfBytes b < groupOrder := by
  obtain ⟨pos, lo, pos', hi⟩ := validParts parts ok
  obtain ⟨total, lenA, lenB, eq, l, r, value, bound⟩ := Der.eq_of_strictParts_eq_some parts
  obtain ⟨a, p, rfl, left, first, ha⟩ := significant xs pos lo
  obtain ⟨b, q, rfl, right, second, hb⟩ := significant ys pos' hi
  simp only [shortContent, List.length_append, List.length_replicate] at l r value bound
  have fit : 4 + (p + a.length) + (q + b.length) < 128 := by omega
  refine ⟨a, b, p, q, ⟨left, right, first, second, fit, ?_⟩, ha, hb⟩
  have seq : UInt8.ofNat (4 + (p + a.length) + (q + b.length)) = total := by
    apply UInt8.toNat_inj.mp
    rw [shortByte fit]
    omega
  rw [eq, shortBody, seq, l, r, UInt8.ofNat_toNat, UInt8.ofNat_toNat,
    List.append_assoc, List.append_assoc]
  rfl

/-- Every strict DER body accepted by the independent parser has
a short-form representation with two nonzero in-range fields. -/
theorem shortPair_of_strict (strict : Der.isStrict body = true) (ok : signatureParses body = true) :
    ∃ a b p q, ShortPair body a b p q ∧ natOfBytes a < groupOrder ∧
      natOfBytes b < groupOrder := by
  cases parts : Der.strictParts body with
  | none => simp [Der.isStrict, parts] at strict
  | some pair => exact shortPair_of_parts parts ok

end BtcLean.Impl.ISA.Spend.KeyHashFixture
