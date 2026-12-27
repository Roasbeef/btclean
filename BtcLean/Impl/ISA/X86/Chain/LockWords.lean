import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # Relative lock times in registers on x86-64

  The code tests the flags of a sequence number in 32 bits and adds the lock by
  height in 32 bits.

  Checked claims:
  * `sign_disabled` and `bit_by_height`: the tests of the flags.
  * `height_word` and `seconds_word`: the values of the two locks.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic

/-- The sign bit switches the relative lock off. -/
theorem sign_disabled (x : UInt32) :
    x.toBitVec.toInt < 0 ↔ x &&& sequenceLockTimeDisableFlag ≠ 0 := by
  rw [← sequence_disabled, BitVec.toInt_signExtend_of_le (by decide)]

/-- Bit 22 selects a lock by height. -/
theorem bit_by_height (x : UInt32) :
    x.toBitVec &&& 4194304#32 = 0#32 ↔ x &&& sequenceLockTimeTypeFlag = 0 := by
  rw [← UInt32.toBitVec_inj, UInt32.toBitVec_and]
  rfl

/-- A small integer in 32 bits. -/
theorem toInt_ofInt32 {z : Int} (low : -2 ^ 31 ≤ z) (high : z < 2 ^ 31) :
    (BitVec.ofInt 32 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The low half of the sequence number is the value. -/
theorem value_word (x : UInt32) : ((x.toBitVec.setWidth 64).setWidth 16).setWidth 64 =
    BitVec.ofNat 64 (relativeLockValue x) := by
  apply BitVec.eq_of_toNat_eq
  have := relative_lt x
  have low : relativeLockValue x = x.toNat % 2 ^ 16 := by
    rw [relativeLockValue, ← Nat.and_two_pow_sub_one_eq_mod]
    rfl
  rw [BitVec.toNat_ofNat, low, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  change x.toNat % _ % _ % _ = _
  omega

/-- The last height without the lock. -/
theorem height_word {h : Nat} (small : h < 2 ^ 31) (x : UInt32) :
    (((BitVec.ofNat 64 h).setWidth 32).setWidth 64 +
      (((x.toBitVec.setWidth 64).setWidth 16).setWidth 64 +
        18446744073709551615#64)).setWidth 32 =
      BitVec.ofInt 32 ((h : Int) + (relativeLockValue x : Int) - 1) := by
  rw [value_word, narrow_ofNat, wide_small (by omega), time_lock, half_ofInt, Int.add_comm]

/-- The value of a lock by time in seconds. -/
theorem seconds_word (x : UInt32) : (x.toBitVec <<< 9 &&& 33553920#32).setWidth 64 =
    BitVec.ofNat 64 (relativeLockSeconds x) := by
  apply BitVec.eq_of_toNat_eq
  have small := relative_lt x
  rw [show 33553920#32 = 65535#32 <<< 9 by decide, ← BitVec.shiftLeft_and_distrib,
    relativeLockSeconds, sequenceLockTimeGranularity, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change relativeLockValue x * _ % _ % _ = _
  omega

/-- The height below, but not below the genesis block. -/
theorem below_word {h : Nat} (small : h < 2 ^ 31) :
    (if ((((BitVec.ofNat 64 h).setWidth 32).setWidth 64 + 18446744073709551615#64).setWidth
        32).toInt < 0 then 0#32
      else (((BitVec.ofNat 64 h).setWidth 32).setWidth 64 + 18446744073709551615#64).setWidth 32) =
      BitVec.ofNat 32 (h - 1) := by
  cases h with
  | zero => decide
  | succ h =>
    have value : (((BitVec.ofNat 64 (h + 1)).setWidth 32).setWidth 64 +
        18446744073709551615#64).setWidth 32 = BitVec.ofNat 32 h := by
      bv_omega
    rw [value, toInt_small32 (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

end BtcLean.Impl.ISA.X86.Chain
