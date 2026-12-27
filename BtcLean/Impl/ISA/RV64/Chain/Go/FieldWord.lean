import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # A number that Go puts together from bytes

  Checked claims:
  * `join_byte`, `join_over`: the next byte of a little-endian number.
  * `low_sixteen`: a number of two bytes keeps its value in a register for 16 bits.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.ISA.Symbolic

/-- The byte `b` stands `k` bits above the number `a`. -/
theorem join_byte {a b k : Nat} (low : a < 2 ^ k) (small : a + 2 ^ k * b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< k = BitVec.ofNat 64 (a + 2 ^ k * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [shift_left, BitVec.toNat_or, toNat_small (by omega),
    toNat_small (by rw [Nat.mul_comm]; omega), toNat_small small, Nat.mul_comm b, Nat.or_comm,
    Nat.add_comm, Nat.two_pow_add_eq_or_of_lt low]

/-- The same with the operands in the other order. -/
theorem join_over {a b k : Nat} (low : a < 2 ^ k) (small : a + 2 ^ k * b < 2 ^ 64) :
    BitVec.ofNat 64 b <<< k ||| BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 2 ^ k * b) :=
  (BitVec.or_comm _ _).trans (join_byte low small)

/-- The upper bits of a small number are zero. -/
theorem low_sixteen {a : Nat} (small : a < 2 ^ 16) :
    BitVec.ofNat 64 a <<< 48 >>> 48 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, shift_left, toNat_small (by omega),
    toNat_small (by omega), Nat.mul_div_cancel _ (by decide)]

end BtcLean.Impl.ISA.RV64.Go
