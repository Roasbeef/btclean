import BtcLean.Impl.ISA.Secp.Group

/-!
  # Half of a field element

  The code adds the prime to an odd number, and then it shifts the number.

  Checked claims:
  * An equation between bit vectors shows that a result is the half of an element.
-/

namespace BtcLean.Impl.ISA.Secp

set_option exponentiation.threshold 400

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tape
open BtcLean.Secp256k1 (fieldPrime)

/-- Two times the result is the argument, or it is the sum of the argument and the prime. -/
theorem field_half {w : Nat → Word} {x z : List Operand} {m n : Nat}
    (hx : Within (x.map (·.of w)) (magnitude m)) (hz : Within (z.map (·.of w)) (magnitude n))
    (small : highest 52 (magnitude m) < 2 ^ 300 ∧ highest 52 (magnitude n) < 2 ^ 300)
    (h : wide 52 (z.map (·.of w)) <<< 1 = wide 52 (x.map (·.of w)) ∨
      wide 52 (z.map (·.of w)) <<< 1 =
        wide 52 (x.map (·.of w)) + BitVec.ofNat 320 fieldPrime) :
    2 * field w z = field w x := by
  have lx := Nat.lt_of_le_of_lt (limbs_le (b := 52) hx) small.1
  have lz := Nat.lt_of_le_of_lt (limbs_le (b := 52) hz) small.2
  have vx := wide_value (Nat.lt_trans lx (by decide))
  have vz := wide_value (Nat.lt_trans lz (by decide))
  have double : (wide 52 (z.map (·.of w)) <<< 1).toNat = 2 * limbs 52 (z.map (·.of w)) := by
    rw [BitVec.toNat_shiftLeft, vz, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [field, field, element, element]
  rcases h with h | h
  · have : 2 * limbs 52 (z.map (·.of w)) = limbs 52 (x.map (·.of w)) := by
      rw [← double, h, vx]
    exact_mod_cast congrArg (Nat.cast (R := ZMod fieldPrime)) this
  · have small : fieldPrime < 2 ^ 300 := by decide
    have : 2 * limbs 52 (z.map (·.of w)) = limbs 52 (x.map (·.of w)) + fieldPrime := by
      rw [← double, h, BitVec.toNat_add, vx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := fieldPrime)
        (by omega), Nat.mod_eq_of_lt (by omega)]
    have := congrArg (Nat.cast (R := ZMod fieldPrime)) this
    push_cast at this
    rw [this, ZMod.natCast_self, add_zero]

end BtcLean.Impl.ISA.Secp
