import BtcLean.Impl.ISA.Direct
import BtcLean.Script.Num

/-!
  # The bytes of a Script number, one at a time

  btcd writes a number in a loop. Each pass stores the low byte of the
  magnitude and shifts the magnitude down by eight bits. After the loop the
  sign goes into the last byte, or into one more byte if the last byte uses its
  high bit.

  Checked claims:
  * The loop runs once for each byte of the magnitude, and pass `i` stores the
    byte with index `i`.
  * The last step gives the minimal encoding of the number.
  * A number below 2^63 in magnitude has at most eight bytes.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

/-- The magnitude has a byte with index `i` if it is not used up after `i` passes. -/
theorem magnitude_more (n i : Nat) : i < (magnitudeBytes n).length ↔ n / 256 ^ i ≠ 0 := by
  induction i generalizing n with
  | zero =>
    by_cases zero : n = 0
    · simp [zero]
    simp [magnitudeBytes_of_ne_zero zero, zero]
  | succ i ih =>
    by_cases zero : n = 0
    · simp [zero]
    rw [magnitudeBytes_of_ne_zero zero, List.length_cons, Nat.succ_lt_succ_iff, ih (n / 256),
      Nat.div_div_eq_div_mul, ← pow_succ']

/-- The byte that pass `i` stores. -/
theorem magnitude_byte (n i : Nat) (h : i < (magnitudeBytes n).length) :
    (magnitudeBytes n)[i] = UInt8.ofNat (n / 256 ^ i % 256) := by
  induction i generalizing n with
  | zero =>
    have zero : n ≠ 0 := by rintro rfl; simp at h
    simp [magnitudeBytes_of_ne_zero zero]
  | succ i ih =>
    have zero : n ≠ 0 := by rintro rfl; simp at h
    have := h
    rw [magnitudeBytes_of_ne_zero zero, List.length_cons, Nat.succ_lt_succ_iff] at this
    simp only [magnitudeBytes_of_ne_zero zero, List.getElem_cons_succ]
    rw [ih (n / 256) this, Nat.div_div_eq_div_mul, ← pow_succ']

/-- The magnitude of a machine integer has at most eight bytes. -/
theorem magnitude_few {n : Nat} (small : n < 2 ^ 63) : (magnitudeBytes n).length ≤ 8 :=
  magnitudeBytes_length_le (small.trans (by decide))

/-- An eighth byte leaves the high bit free for the sign. -/
theorem magnitude_last {n : Nat} {low : List UInt8} {top : UInt8} (small : n < 2 ^ 63)
    (split : magnitudeBytes n = low ++ [top]) (full : low.length = 7) : top.toNat < 128 := by
  have value := littleEndianValue_magnitudeBytes n
  rw [split, littleEndianValue_append, full] at value
  simp only [littleEndianValue, Nat.mul_zero, Nat.add_zero] at value
  omega

/-- The encoding puts the sign into the last byte of the magnitude or into one
more byte. -/
theorem encode_split {n : Int} {low : List UInt8} {top : UInt8}
    (split : magnitudeBytes n.natAbs = low ++ [top]) :
    encode n = if top.toNat < 128 then low ++ [if n < 0 then top ||| 0x80 else top] else
      low ++ [top, if n < 0 then 0x80 else 0] := by
  have sign (small : top.toNat < 128) : top + 0x80 = top ||| 0x80 := by
    rw [← UInt8.toNat_inj, UInt8.toNat_add, UInt8.toNat_or]
    have byte : top.toNat ||| 128 = 2 ^ 7 * 1 + top.toNat := by
      rw [Nat.or_comm, Nat.two_pow_add_eq_or_of_lt (by omega)]
    change (top.toNat + 128) % 256 = top.toNat ||| 128
    omega
  simp only [encode, split, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.reverse_reverse]
  by_cases small : top.toNat < 128
  · rw [ite_eq_left small, ite_eq_left small, sign small]
  rw [ite_eq_right small, ite_eq_right small]

/-- The encoding of a machine integer has at most eight bytes. -/
theorem encode_few {n : Int} (small : n.natAbs < 2 ^ 63) : (encode n).length ≤ 8 := by
  refine encode_length_le (k := 8) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast small

end BtcLean.Impl.ISA.Spend
