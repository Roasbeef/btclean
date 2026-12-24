import BtcLean.Impl.ISA.RV64.CoreStrictDer
import BtcLean.Impl.ISA.X86.EvalPubKeyLaxSequence

/-!
  # The lax DER headers by position

  The reference parser consumes a list of bytes. Core keeps positions in
  one signature. These facts connect the two.

  Checked claims:
  * A header at a position reads the byte at that position.
  * Leading zeros of a length can be skipped one at a time.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Secp256k1
open X86.Eval.Strict (octet small)
open X86.Eval.PubKey (sequenceBytes)

variable {body : List UInt8} {q c n : Nat}

/-- The byte at a position and the bytes behind it. -/
theorem drop_octet (lt : q < body.length) :
    ∃ b : UInt8, b.toNat = octet body q ∧ body.drop q = b :: body.drop (q + 1) := by
  refine ⟨body[q], ?_, List.drop_eq_getElem_cons lt⟩
  simp [octet, List.getD, lt]

/-- The outer header by position. -/
theorem sequence_at (two : 2 ≤ body.length) (tag : octet body 0 = 48) :
    sequenceBytes body = if octet body 1 < 128 then some (body.drop 2) else
      if octet body 1 - 128 ≤ body.length - 2 then some (body.drop (2 + (octet body 1 - 128)))
      else none := by
  obtain ⟨a, ha, da⟩ := drop_octet (body := body) (q := 0) (by omega)
  obtain ⟨b, hb, db⟩ := drop_octet (body := body) (q := 1) (by omega)
  have ha : a = 48 := UInt8.toNat_inj.mp (ha.trans tag)
  rw [List.drop_zero] at da
  rw [show sequenceBytes body = sequenceBytes (a :: body.drop 1) from congrArg _ da, sequenceBytes,
    ite_eq_left ha, db, Der.skipSequenceLength, hb]
  simp only [List.length_drop, List.drop_drop]

/-- A signature without the sequence tag. -/
theorem sequence_bad (one : 1 ≤ body.length) (tag : octet body 0 ≠ 48) :
    sequenceBytes body = none := by
  obtain ⟨a, ha, da⟩ := drop_octet (body := body) (q := 0) (by omega)
  rw [List.drop_zero] at da
  rw [da, sequenceBytes, ite_eq_right]
  rintro rfl
  exact tag ha.symm

/-- The significant bytes of a length. -/
def digitsAt (body : List UInt8) (q c : Nat) : List UInt8 :=
  ((body.drop q).take c).dropWhile (· == 0)

/-- A leading zero does not count. -/
theorem digits_zero (lt : q < body.length) (zero : octet body q = 0) :
    digitsAt body q (c + 1) = digitsAt body (q + 1) c := by
  obtain ⟨b, hb, db⟩ := drop_octet lt
  have hb : b = 0 := UInt8.toNat_inj.mp (hb.trans zero)
  rw [digitsAt, db, List.take_succ_cons, List.dropWhile_cons_of_pos (by simp [hb]), digitsAt]

/-- Any other byte starts the significant part. -/
theorem digits_some (lt : q < body.length) (some : octet body q ≠ 0) :
    digitsAt body q (c + 1) = (body.drop q).take (c + 1) := by
  obtain ⟨b, hb, db⟩ := drop_octet lt
  have hb : b ≠ 0 := by
    rintro rfl
    exact some hb.symm
  rw [digitsAt, db, List.take_succ_cons, List.dropWhile_cons_of_neg (by simp [hb])]

/-- An integer header by position. The length has one byte. -/
theorem integer_short (lt : q + 1 < body.length) (tag : octet body q = 2)
    (short : octet body (q + 1) < 128) :
    Der.readInteger (body.drop q) = if octet body (q + 1) ≤ body.length - (q + 2) then
      some ((body.drop (q + 2)).take (octet body (q + 1)),
        body.drop (q + 2 + octet body (q + 1))) else none := by
  obtain ⟨a, ha, da⟩ := drop_octet (body := body) (q := q) (by omega)
  obtain ⟨b, hb, db⟩ := drop_octet lt
  have ha : a = 2 := UInt8.toNat_inj.mp (ha.trans tag)
  rw [da, Der.readInteger, ite_eq_left ha, db, Der.readIntegerLength, hb, ite_eq_left short]
  simp only [List.length_drop, List.drop_drop, Nat.add_assoc, Nat.reduceAdd]

/-- An integer header by position. The length has `c` more bytes. -/
theorem integer_long (lt : q + 1 < body.length) (tag : octet body q = 2)
    (count : octet body (q + 1) = 128 + c) :
    Der.readInteger (body.drop q) = if c ≤ body.length - (q + 2) ∧
        (digitsAt body (q + 2) c).length < 4 ∧
        natOfBytes (digitsAt body (q + 2) c) ≤ body.length - (q + 2 + c) then
      some ((body.drop (q + 2 + c)).take (natOfBytes (digitsAt body (q + 2) c)),
        body.drop (q + 2 + c + natOfBytes (digitsAt body (q + 2) c))) else none := by
  obtain ⟨a, ha, da⟩ := drop_octet (body := body) (q := q) (by omega)
  obtain ⟨b, hb, db⟩ := drop_octet lt
  have ha : a = 2 := UInt8.toNat_inj.mp (ha.trans tag)
  rw [da, Der.readInteger, ite_eq_left ha, db, Der.readIntegerLength, hb, count,
    ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.length_drop, List.drop_drop, Nat.add_assoc,
    Nat.reduceAdd]
  have eq : ((body.drop (q + 2)).take c).dropWhile (· == 0) = digitsAt body (q + 2) c := rfl
  rw [eq]
  by_cases one : c ≤ body.length - (q + 2)
  · rw [ite_eq_left one]
    by_cases two : (digitsAt body (q + 2) c).length < 4
    · rw [ite_eq_left two]
      simp only [List.length_drop, List.drop_drop, one, two, true_and, Nat.add_assoc]
    · rw [ite_eq_right two, ite_eq_right (by tauto)]
  · rw [ite_eq_right one, ite_eq_right (by tauto)]

/-- A missing or different tag. -/
theorem integer_bad (bad : body.length ≤ q + 1 ∨ octet body q ≠ 2) :
    Der.readInteger (body.drop q) = none := by
  by_cases lt : q < body.length
  · obtain ⟨a, ha, da⟩ := drop_octet lt
    rw [da, Der.readInteger]
    by_cases tag : a = 2
    · rw [ite_eq_left tag, List.drop_eq_nil_of_le (bad.resolve_right fun h => h (by
        rw [← ha, tag]; rfl))]
      rfl
    · rw [ite_eq_right tag]
  · rw [List.drop_eq_nil_of_le (by omega)]
    rfl

end BtcLean.Impl.ISA.RV64.CoreSpend
