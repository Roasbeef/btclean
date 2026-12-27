import BtcLean.Impl.ISA.RV64.Chain.LockWords
import BtcLean.Impl.ISA.X86.Chain.BtcdNode
import Std.Tactic.BVDecide

/-!
  # Words for relative lock times on x86-64

  Checked claims:
  * `bit_disable` and `bit_seconds`: BT tests the flags of a sequence number.
  * `lock_low`: a move of 16 bits has the value of the lock.
  * `lock_word`: the sum for a lock in blocks.
  * `lock_seconds`: the sum for a lock in seconds.
  * `before_coin`: the height below the coin.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.ISA.RV64.Go (epoch)
open BtcLean.Impl.ISA.RV64.Chain (lock_clock ofInt_small)
open BtcLean.Impl.ISA.Symbolic Go

/-- A sequence number in the low half of a register. -/
theorem sequence_word (s : UInt32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 s.toNat) = s.toBitVec := by
  have := s.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
  omega

/-- The flag that turns the lock off. -/
theorem bit_disable (s : UInt32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 s.toNat)).getLsbD 31 = false ↔
      s &&& sequenceLockTimeDisableFlag = 0 := by
  rw [sequence_word]
  unfold sequenceLockTimeDisableFlag
  bv_decide

/-- The flag for a lock in seconds. -/
theorem bit_seconds (s : UInt32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 s.toNat)).getLsbD 22 = false ↔
      s &&& sequenceLockTimeTypeFlag = 0 := by
  rw [sequence_word]
  unfold sequenceLockTimeTypeFlag
  bv_decide

/-- The value of the lock is in the low 16 bits. -/
theorem lock_low (s : UInt32) : BitVec.setWidth 64 (BitVec.setWidth 16 (BitVec.ofNat 64 s.toNat)) =
    BitVec.ofNat 64 (relativeLockValue s) := by
  have := s.toNat_lt
  unfold relativeLockValue
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_and, show sequenceLockTimeMask.toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- LEA subtracts one from a number of 32 bits. -/
theorem less_nat {v : Nat} (low : v < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 v + 18446744073709551615#64) = BitVec.ofInt 32 (v - 1) := by
  rw [less_one_of low, BitVec.sub_eq_add_neg, show -1#32 = BitVec.ofInt 32 (-1) from rfl,
    ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  rfl

/-- The sum for a lock in blocks. -/
theorem lock_word {height v : Nat} (low : height + v < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.ofNat 64 height) +
      BitVec.setWidth 32 (BitVec.ofNat 64 v + 18446744073709551615#64) =
        BitVec.ofInt 32 (height + v - 1) := by
  rw [less_nat (by omega), narrow_ofNat, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 1
  omega

/-- The sum for a lock in seconds. -/
theorem lock_seconds {v clock : Nat} (small : v ≤ 65535) :
    BitVec.ofNat 64 v <<< 9 + (BitVec.ofNat 64 (clock + epoch) + 18446744011573954815#64) =
      BitVec.ofInt 64 ((clock : Int) + (v <<< 9 : Nat) - 1) := by
  rw [← lock_clock small, narrow_ofNat, wide_small (by omega)]

/-- A height of four bytes as a signed number. -/
theorem lock_signed {w : BitVec 32} {x : Int} (h : BitVec.signExtend 64 w = BitVec.ofInt 64 x)
    (low : -2 ^ 31 ≤ x) (high : x < 2 ^ 31) : w.toInt = x := by
  rw [← BitVec.toInt_signExtend_of_le (v := 64) (by decide), h, ofInt_small (by omega) (by omega)]

/-- The program has written a height of four bytes. -/
theorem lock_written {x : Int} (low : -2 ^ 31 ≤ x) (high : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 x) = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), ofInt_small (by omega) (by omega),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-- The height below the coin. It is zero for a coin at height zero. -/
theorem before_coin {height : Nat} (low : height < 2 ^ 31) :
    (if (BitVec.setWidth 32 (BitVec.ofNat 64 height + 18446744073709551615#64)).toInt < 0 then 0#32
      else BitVec.setWidth 32 (BitVec.ofNat 64 height + 18446744073709551615#64)) =
        BitVec.ofNat 32 (height - 1) := by
  rw [less_nat (by omega), BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  split
  · have : height = 0 := by omega
    subst this
    rfl
  · rw [← BitVec.ofInt_natCast]
    congr 1
    omega

end BtcLean.Impl.ISA.X86.Chain
