import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.Symbolic.Words
import Std.Tactic.BVDecide

/-!
  # Lengths and capacities of slices as machine words

  Go computes the new pointer of a slice without a branch: the sign of the
  difference between a length and a capacity gives a mask.

  Checked claims:
  * Differences and sums with small numbers do not wrap.
  * The sign mask has all bits exactly if the first number is smaller.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Core.Sha (slice)

/-- An empty slice. -/
theorem slice_none {m : Memory} {x : Word} : slice m x 0 = [] := rfl

/-- Two ranges that are apart do not start at the same address. -/
theorem apart_ne {a b : Word} {i j : Nat} (h : Apart (a, i) (b, j)) (one : 0 < i) (two : 0 < j) :
    a ≠ b := by
  rintro rfl
  exact h a (by simpa using hits_offset one) (by simpa using hits_offset two)

/-- The remaining bytes after a step. -/
theorem count_sub {a b k : Nat} (le : k + a ≤ b) :
    BitVec.ofNat 64 (b - k) - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - (k + a)) := by
  rw [show b - k = b - (k + a) + a by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- The remaining bytes after a step, where the machine adds a negative number. -/
theorem count_lower {a w : Nat} {x : Word} (neg : x = -BitVec.ofNat 64 w) (le : w ≤ a) :
    BitVec.ofNat 64 a + x = BitVec.ofNat 64 (a - w) := by
  rw [neg, ← BitVec.sub_eq_add_neg]
  have := count_sub (k := 0) (a := w) (b := a) (by omega)
  rwa [Nat.sub_zero, Nat.zero_add] at this

private theorem sign (x y : Word) (ha : x.msb = false) (hb : y.msb = false) :
    (x - y).sshiftRight 63 = if x < y then BitVec.allOnes 64 else 0#64 := by
  split <;> bv_decide

/-- The sign of a difference as a mask. -/
theorem count_mask {a b : Nat} (one : a < 2 ^ 63) (two : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b).sshiftRight 63 =
      if a < b then BitVec.allOnes 64 else 0#64 := by
  have low {x : Nat} (lt : x < 2 ^ 63) : (BitVec.ofNat 64 x).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, toNat_small (by omega)]
    omega
  have less : a < b ↔ BitVec.ofNat 64 a < BitVec.ofNat 64 b := by
    rw [BitVec.lt_def, toNat_small (by omega), toNat_small (by omega)]
  simp only [less, sign _ _ (low one) (low two)]

/-- The full blocks of a number of bytes. -/
theorem full_blocks {a : Nat} (small : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& 18446744073709551552#64 = BitVec.ofNat 64 (64 * (a / 64)) := by
  have split : BitVec.ofNat 64 a &&& 18446744073709551552#64 = BitVec.ofNat 64 a >>> 6 <<< 6 := by
    generalize BitVec.ofNat 64 a = x
    bv_decide
  rw [split]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, toNat_small small,
    toNat_small (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

end BtcLean.Impl.ISA.RV64.Wide
