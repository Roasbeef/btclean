import BtcLean.Impl.ISA.Core.SecpShortPair

/-!
  # Length fields in the legacy lax parser

  The sequence header only skips bytes. An INTEGER length
  uses its significant digits even when the original length
  field includes several leading zeros.

  Checked claims:
  * Splitting a field preserves its exact padding and significant digits.
  * Both length readers consume exactly the given field.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- A sequence length skips one byte or the stated number of additional
bytes. The skipped bytes carry no constraint on the following content. -/
def SequenceLength (xs : List UInt8) : Prop :=
  ∃ tag : UInt8, (xs = [tag] ∧ tag.toNat < 128) ∨
    ∃ bytes, xs = tag :: bytes ∧ tag.toNat = 128 + bytes.length

/-- A long INTEGER length can have arbitrary zero padding before
at most three significant digits. A short length gives the value directly. -/
def IntegerLength (xs : List UInt8) (n : Nat) : Prop :=
  ∃ tag : UInt8, (xs = [tag] ∧ tag.toNat < 128 ∧ n = tag.toNat) ∨
    ∃ digits pad, xs = tag :: shortContent digits pad ∧
      tag.toNat = 128 + pad + digits.length ∧ digits.head? ≠ some 0 ∧
      digits.length < 4 ∧ n = natOfBytes digits

variable {xs tail digits : List UInt8} {n : Nat}

/-- Any byte string splits into the exact initial run of zero
bytes and the digits left by dropping that run. -/
theorem splitLaxDigits (xs : List UInt8) :
    ∃ digits pad, xs = shortContent digits pad ∧ digits.head? ≠ some 0 ∧
      xs.dropWhile (· == 0) = digits := by
  induction xs with
  | nil => exact ⟨[], 0, rfl, by simp, rfl⟩
  | cons x xs ih =>
    by_cases zero : x = 0
    · subst x
      obtain ⟨a, p, eq, head, drop⟩ := ih
      refine ⟨a, p + 1, ?_, head, ?_⟩
      · rw [eq, shortContent, shortContent, List.replicate_succ, List.cons_append]
      · simpa using drop
    · exact ⟨x :: xs, 0, rfl, by simpa using zero, by simp [zero]⟩

/-- Removing zero bytes from a padded significant part leaves those
digits, including when there are no significant digits. -/
theorem drop_shortContent (head : digits.head? ≠ some 0) (pad : Nat) :
    (shortContent digits pad).dropWhile (· == 0) = digits := by
  induction pad with
  | zero =>
    cases digits with
    | nil => rfl
    | cons x xs =>
      have ne : x ≠ 0 := by simpa using head
      simp [shortContent, ne]
  | succ p ih => simpa [shortContent, List.replicate_succ] using ih

/-- Skipping a legal sequence length leaves the following bytes
unchanged, regardless of the encoded sequence length. -/
theorem SequenceLength.skip (h : SequenceLength xs) (tail : List UInt8) :
    Der.skipSequenceLength (xs ++ tail) = some tail := by
  obtain ⟨tag, (⟨rfl, small⟩ | ⟨bytes, rfl, count⟩)⟩ := h
  · exact ite_eq_left small
  rw [List.cons_append, Der.skipSequenceLength, ite_eq_right (by omega)]
  rw [show tag.toNat - 128 = bytes.length by omega, ite_eq_left (by simp), List.drop_left]

/-- Reading an INTEGER length returns its value and the original
suffix for both the short and long forms. -/
theorem IntegerLength.read (h : IntegerLength xs n) (tail : List UInt8) :
    Der.readIntegerLength (xs ++ tail) = some (n, tail) := by
  obtain ⟨tag, (⟨rfl, small, rfl⟩ | ⟨a, p, rfl, count, head, width, rfl⟩)⟩ := h
  · exact ite_eq_left small
  have size : tag.toNat - 128 = (shortContent a p).length := by
    simp only [shortContent, List.length_append, List.length_replicate]
    omega
  rw [List.cons_append, Der.readIntegerLength, ite_eq_right (by omega)]
  dsimp only
  rw [size, ite_eq_left (by simp), List.take_left, List.drop_left,
    drop_shortContent head, ite_eq_left width]

end BtcLean.Impl.ISA.Core.SecpParse
