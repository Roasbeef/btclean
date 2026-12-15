import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # The size check before legacy public key validation

  Core examines the first byte of a nonempty vector and compares the
  remaining length before copying the key. This test cannot establish
  curve membership or the parity condition on a hybrid key.

  Checked claims:
  * Every successful SEC1 parse has the indicated tag and length.
  * A wrong length or an unsupported tag therefore precludes parsing.
  * Every nonempty key of a length other than 33 or 65 fails the test.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Secp256k1

/-- The complete public key size selected by a leading SEC1 byte,
or zero when the byte does not encode a public key. -/
def keySize (tag : UInt8) : Nat :=
  if tag = 2 ∨ tag = 3 then 33 else if tag = 4 ∨ tag = 6 ∨ tag = 7 then 65 else 0

/-- The vector is nonempty and its byte count matches the leading tag. -/
def HasKeyShape : List UInt8 → Prop
  | [] => False
  | tag :: rest => (tag :: rest).length = keySize tag

/-- A successful SEC1 parse has the required number of bytes for its tag. -/
theorem keyShape_of_parse {bytes : List UInt8} {point : Point}
    (ok : parseSec1 bytes = some point) : HasKeyShape bytes := by
  cases bytes with
  | nil => simp [parseSec1] at ok
  | cons tag rest =>
    rw [HasKeyShape, List.length_cons, keySize]
    rw [parseSec1] at ok
    by_cases compressed : rest.length = 32 ∧ (tag = 2 ∨ tag = 3)
    · rw [ite_eq_left compressed.2, compressed.1]
    rw [ite_eq_right compressed] at ok
    by_cases extended : rest.length = 64 ∧ (tag = 4 ∨ tag = 6 ∨ tag = 7)
    · rw [extended.1]
      rcases extended.2 with rfl | rfl | rfl <;> decide
    rw [ite_eq_right extended] at ok
    contradiction

/-- No encoding accepted by the independent parser can fail the initial
tag and length test, irrespective of the signature and digest. -/
theorem keyParses_of_bad_shape {bytes : List UInt8} (bad : ¬ HasKeyShape bytes) :
    keyParses bytes = false := by
  unfold keyParses
  cases h : parseSec1 bytes with
  | none => rfl
  | some p => exact (bad (keyShape_of_parse h)).elim

/-- Public key lengths other than 33 and 65 cannot pass the first test. -/
theorem badShape_of_length {bytes : List UInt8}
    (short : bytes.length ≠ 33) (long : bytes.length ≠ 65) : ¬ HasKeyShape bytes := by
  cases bytes with
  | nil => simp [HasKeyShape]
  | cons tag rest =>
    rw [HasKeyShape, keySize]
    split_ifs <;> first | assumption | simp

end BtcLean.Impl.ISA.Spend
