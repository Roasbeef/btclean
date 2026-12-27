import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The height of the second pointer in the registers of x86-64

  The compiler computes `skipHeight` with subtractions and masks of 32 bits.
  `BuildSkip` and `GetAncestor` have the same computation.

  Checked claims:
  * `even_skip`, `odd_skip`: the computations give `skipHeight`.
  * `parity`: the test of the lowest bit selects the computation.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- Counting down in 32 bits. The code adds the negative number `c`. -/
theorem less {a : Nat} (b c : Nat) (sum : b + c = 2 ^ 64) (le : b ≤ a) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 c).setWidth 32 = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- Subtraction in 32 bits. -/
theorem minus {a : Nat} (b : Nat) (le : b ≤ a) (small : b < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The test of the lowest bit. -/
theorem parity (a : Nat) : (BitVec.ofNat 64 a).setWidth 8 &&& 1#8 = 0#8 ↔ a % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change _ &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod]
  omega

private theorem low_small {a : Nat} (small : a < 2 ^ 31) : lowClear a < 2 ^ 31 :=
  lt_of_le_of_lt Nat.and_le_left small

/-- The computation for an even height. -/
theorem even_skip {n : Nat} (even : n % 2 = 0) (some : 2 ≤ n) (small : n < 2 ^ 31) :
    (BitVec.ofNat 32 (n - 1) &&& BitVec.ofNat 32 n).setWidth 64 =
      BitVec.ofNat 64 (skipHeight n) := by
  rw [skipHeight, ite_eq_right (by omega), ite_eq_right (by omega), BitVec.and_comm,
    ← BitVec.ofNat_and]
  exact wide_small (lt_trans (low_small small) (by decide))

private theorem clear {a : Nat} (small : a < 2 ^ 31) :
    (BitVec.ofNat 64 a + 18446744073709551615#64).setWidth 32 &&& BitVec.ofNat 32 a =
      BitVec.ofNat 32 (lowClear a) := by
  cases a with
  | zero => decide
  | succ a =>
    rw [less 1 18446744073709551615 rfl (by omega), BitVec.and_comm, ← BitVec.ofNat_and]
    rfl

/-- The computation for an odd height. -/
theorem odd_skip {n : Nat} (odd : n % 2 = 1) (some : 3 ≤ n) (small : n < 2 ^ 31) :
    (((((BitVec.ofNat 32 (n - 2) &&& BitVec.ofNat 32 (n - 1)).setWidth 64 +
        18446744073709551615#64).setWidth 32 &&&
      (BitVec.ofNat 32 (n - 2) &&& BitVec.ofNat 32 (n - 1))) + 1#32).setWidth 64) =
      BitVec.ofNat 64 (skipHeight n) := by
  have first : lowClear (n - 1) ≤ n - 1 := Nat.and_le_left
  have second : lowClear (lowClear (n - 1)) ≤ lowClear (n - 1) := Nat.and_le_left
  rw [skipHeight, ite_eq_right (by omega), ite_eq_left odd,
    BitVec.and_comm (BitVec.ofNat 32 (n - 2)), ← BitVec.ofNat_and,
    show (n - 1) &&& (n - 2) = lowClear (n - 1) from rfl, wide_small (by omega),
    clear (by omega), show 1#32 = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
  exact wide_small (by omega)

end BtcLean.Impl.ISA.X86.Chain
