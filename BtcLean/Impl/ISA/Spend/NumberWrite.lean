import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.Spend.NumberEncode
import BtcLean.Impl.ISA.RV64.DeletionRunning

/-!
  # The loop that writes a Script number to a buffer

  Each pass of btcd's PushInt stores one byte. This module follows the buffer
  through the loop and through the last step, which adds the sign. Both
  architectures make the same stores.

  Checked claims:
  * After the last step the buffer holds the minimal encoding of the number.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

/-- The buffer holds the first `i` bytes of the magnitude `x`. -/
def Digits (buf : Word) (x i : Nat) (m : Memory) : Prop :=
  ∀ j < i, m (buf + word j) = BitVec.ofNat 8 (x / 256 ^ j)

variable {m : Memory} {buf last v : Word} {x i j : Nat} {n : Int}

/-- A store of one byte. -/
theorem store_byte (m : Memory) (a v x : Word) :
    storeLE 1 m a v x = if x = a then v.truncate 8 else m x := by
  unfold storeLE
  by_cases same : x = a
  · subst same
    simp
  have far : ¬(x - a).toNat < 1 := fun h => same (by
    have zero : x - a = 0 := BitVec.eq_of_toNat_eq (by
      rw [show (0 : Word).toNat = 0 from rfl]; omega)
    exact BitVec.sub_eq_iff_eq_add.mp zero |>.trans (BitVec.zero_add _))
  simp only [far, ↓reduceIte, same]

/-- Two bytes of the buffer have different addresses. -/
theorem byte_ne (one : i < 2 ^ 32) (two : j < 2 ^ 32) (ne : i ≠ j) :
    buf + word i ≠ buf + word j := fun same => ne (by
  have eq := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp same)
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
  omega)

/-- One pass stores the next byte. -/
theorem Digits.step (h : Digits buf x i m) (rest : v = BitVec.ofNat 64 (x / 256 ^ i))
    (few : i < 2 ^ 32) : Digits buf x (i + 1) (storeLE 1 m (buf + word i) v) := by
  intro j lt
  rw [store_byte]
  by_cases same : j = i
  · subst same
    rw [ite_eq_left rfl, rest]
    exact BitVec.eq_of_toNat_eq (by simp)
  rw [ite_eq_right (byte_ne (by omega) few same)]
  exact h j (by omega)

/-- The rest after one pass. -/
theorem rest_step (small : x < 2 ^ 63) :
    BitVec.ofNat 64 (x / 256 ^ i) >>> 8 = BitVec.ofNat 64 (x / 256 ^ (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have le := Nat.div_le_self x (256 ^ i)
  have le' := Nat.div_le_self x (256 ^ (i + 1))
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul]
  rfl

/-- The loop goes on as long as the magnitude has more bytes. -/
theorem rest_more (small : x < 2 ^ 63) :
    0 < (BitVec.ofNat 64 (x / 256 ^ i)).toInt ↔ i < (magnitudeBytes x).length := by
  have le := Nat.div_le_self x (256 ^ i)
  rw [magnitude_more]
  generalize x / 256 ^ i = b at le ⊢
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The magnitude of a number in a register. -/
theorem magnitude_word (small : n.natAbs < 2 ^ 63) :
    (if (BitVec.ofInt 64 n).toInt < 0 then -BitVec.ofInt 64 n else BitVec.ofInt 64 n) =
      BitVec.ofNat 64 n.natAbs := by
  have eq : (BitVec.ofInt 64 n).toInt = n := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  rw [eq]
  split
  · rw [← BitVec.ofInt_neg, ← BitVec.ofInt_natCast]
    congr 1
    omega
  rw [← BitVec.ofInt_natCast]
  congr 1
  omega

/-- After the loop nothing is left. -/
theorem rest_done (done : (magnitudeBytes x).length ≤ i) :
    BitVec.ofNat 64 (x / 256 ^ i) = 0 := by
  rw [not_ne_iff.mp fun h => absurd ((magnitude_more x i).mpr h) (by omega)]
  rfl

/-- The magnitude before its last byte, and that byte. -/
theorem magnitude_parts (len : (magnitudeBytes x).length = i + 1) :
    magnitudeBytes x = (magnitudeBytes x).take i ++ [UInt8.ofNat (x / 256 ^ i % 256)] := by
  conv_lhs => rw [← List.take_append_drop i (magnitudeBytes x)]
  rw [List.drop_eq_getElem_cons (by omega), magnitude_byte, List.drop_eq_nil_of_le (by omega)]

/-- The bytes before the last one stay in place. -/
theorem Digits.low {heap : Memory} (h : Digits buf x (i + 1) m)
    (len : (magnitudeBytes x).length = i + 1)
    (same : ∀ j < i, heap (buf + word j) = m (buf + word j)) :
    Stored buf ((magnitudeBytes x).take i) heap := by
  intro j lt
  rw [List.length_take] at lt
  rw [same j (by omega), h j (by omega), List.getElem_take, magnitude_byte]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- Bytes in a row. -/
theorem stored_append {xs ys : List UInt8} (one : Stored buf xs m)
    (two : Stored (buf + word xs.length) ys m) : Stored buf (xs ++ ys) m := by
  intro j lt
  rw [List.length_append] at lt
  rw [List.getElem_append]
  split
  · exact one j (by assumption)
  have at_ := two (j - xs.length) (by omega)
  rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at at_

/-- The last byte of the magnitude, as btcd reads it back. -/
theorem Digits.final (h : Digits buf x (i + 1) m) :
    readLE m (buf + word i) 1 = BitVec.ofNat 64 (x / 256 ^ i % 256) := by
  have at_ := h i (Nat.lt_succ_self i)
  apply BitVec.eq_of_toNat_eq
  simp only [readLE, BitVec.add_zero, at_]
  simp

/-- The last byte takes the sign if its high bit is free. -/
theorem Digits.signed (h : Digits buf n.natAbs (i + 1) m)
    (len : (magnitudeBytes n.natAbs).length = i + 1) (few : i < 8)
    (is : last = BitVec.ofNat 64 (n.natAbs / 256 ^ i % 256)) (free : last &&& 128 = 0) :
    Stored buf (encode n) (if n < 0 then storeLE 1 m (buf + word i) (last ||| -128) else m) ∧
      (encode n).length = i + 1 := by
  have small : n.natAbs / 256 ^ i % 256 < 128 := by
    subst is
    have lt := Nat.mod_lt (n.natAbs / 256 ^ i) (by decide : 0 < 256)
    generalize n.natAbs / 256 ^ i % 256 = b at free lt ⊢
    by_contra! high
    revert free
    interval_cases b <;> decide
  have eq := encode_split (magnitude_parts len)
  rw [ite_eq_left (by simpa using by omega)] at eq
  have size : ((magnitudeBytes n.natAbs).take i).length = i := by rw [List.length_take]; omega
  rw [eq]
  refine ⟨stored_append (h.low len fun j lt => ?_) fun j lt => ?_, by simp [size]⟩
  · split
    · rw [store_byte, ite_eq_right (byte_ne (by omega) (by omega) (by omega))]
    rfl
  obtain rfl : j = 0 := by simpa using lt
  rw [size, show buf + word i + BitVec.ofNat 64 0 = buf + word i from BitVec.add_zero _]
  by_cases neg : n < 0
  · simp only [neg, ↓reduceIte, store_byte, List.getElem_cons_zero, is]
    generalize n.natAbs / 256 ^ i % 256 = b at small ⊢
    interval_cases b <;> decide
  simp only [neg, ↓reduceIte, List.getElem_cons_zero, h i (Nat.lt_succ_self i)]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- Otherwise one more byte takes the sign. -/
theorem Digits.extended (h : Digits buf n.natAbs (i + 1) m)
    (len : (magnitudeBytes n.natAbs).length = i + 1) (few : i < 8)
    (is : last = BitVec.ofNat 64 (n.natAbs / 256 ^ i % 256)) (used : last &&& 128 ≠ 0) :
    Stored buf (encode n)
        (storeLE 1 m (buf + word (i + 1)) (if n < 0 then -128 else 0)) ∧
      (encode n).length = i + 2 := by
  have large : ¬n.natAbs / 256 ^ i % 256 < 128 := by
    subst is
    generalize n.natAbs / 256 ^ i % 256 = b at used ⊢
    intro low
    revert used
    interval_cases b <;> decide
  have eq := encode_split (magnitude_parts len)
  rw [ite_eq_right (by simpa using by omega)] at eq
  have size : ((magnitudeBytes n.natAbs).take i).length = i := by rw [List.length_take]; omega
  rw [eq]
  have keep (j : Nat) (lt : j < i + 1) :
      storeLE 1 m (buf + word (i + 1)) (if n < 0 then -128 else 0) (buf + word j) =
        m (buf + word j) := by
    rw [store_byte, ite_eq_right (byte_ne (by omega) (by omega) (by omega))]
  refine ⟨stored_append (h.low len fun j lt => keep j (by omega)) fun j lt => ?_, by simp [size]⟩
  rw [size, BitVec.add_assoc, word, ← BitVec.ofNat_add]
  have two : j = 0 ∨ j = 1 := by simp at lt; omega
  rcases two with rfl | rfl
  · exact (keep i (Nat.lt_succ_self i)).trans ((h i (Nat.lt_succ_self i)).trans
      (BitVec.eq_of_toNat_eq (by simp)))
  refine (store_byte _ _ _ _).trans ((ite_eq_left rfl).trans ?_)
  by_cases neg : n < 0 <;> simp [neg]

end BtcLean.Impl.ISA.Spend
