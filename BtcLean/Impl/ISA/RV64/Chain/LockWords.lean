import BtcLean.Impl.ISA.BlockRules.CoinLocks
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt

/-!
  # Words for relative lock times in btcd on RV64

  Checked claims:
  * `sequence_mask`, `sequence_zero`: the tests of the bits of a sequence number.
  * `lock_sum`: the lock of an input in blocks.
  * `lock_clock`: the lock of an input in seconds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- A median time has 32 bits. -/
theorem median_small (l : List BlockHeader) : medianTimePast l < 2 ^ 32 := by
  rcases l with _ | ⟨h, l⟩
  · decide
  · obtain ⟨x, -, eq⟩ := medianTimePast_mem (previous := h :: l) (by simp)
    exact eq ▸ x.time.toNat_lt

/-- A small integer comes back. -/
theorem ofInt_small {x : Int} (low : -2 ^ 63 ≤ x) (high : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := BitVec.toInt_ofInt_eq_self (by decide) low high

/-- A mask of a sequence number. -/
theorem sequence_mask (s mask : UInt32) :
    BitVec.ofNat 64 mask.toNat &&& BitVec.ofNat 64 s.toNat =
      BitVec.ofNat 64 (s &&& mask).toNat := by
  have one := s.toNat_lt
  have two := mask.toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, UInt32.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.and_comm, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt Nat.and_le_left (by omega)

/-- The masked number is zero. -/
theorem sequence_zero (s : UInt32) : BitVec.ofNat 64 s.toNat = 0#64 ↔ s = 0 := by
  have one := s.toNat_lt
  rw [← BitVec.toNat_inj, ← UInt32.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rfl

/-- The sum for a lock in blocks. -/
theorem lock_sum {height v : Nat} :
    BitVec.ofNat 64 height + (BitVec.ofNat 64 v + 18446744073709551615#64) =
      BitVec.ofInt 64 (height + v - 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [show (18446744073709551615#64 : Word) = BitVec.ofInt 64 (-1) from rfl,
    ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 2
  omega

/-- The sum for a lock in seconds. -/
theorem lock_clock {v clock : Nat} (small : v ≤ 65535) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) <<< 9 +
      (BitVec.ofNat 64 (clock + epoch) + 18446744011573954815#64) =
        BitVec.ofInt 64 ((clock : Int) + (v <<< 9 : Nat) - 1) := by
  have eq : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) <<< 9 =
      BitVec.ofNat 64 (v <<< 9) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have base : BitVec.ofNat 64 epoch + 18446744011573954815#64 = BitVec.ofInt 64 (-1) := by decide
  rw [eq, BitVec.ofNat_add, BitVec.add_assoc, base, ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast,
    ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 1
  omega

/-- An integer of 32 bits is its own sign extension. -/
theorem ofInt_signed {x : Int} (low : -2 ^ 31 ≤ x) (high : x < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofInt 64 x)) = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_setWidth,
    BitVec.toNat_ofInt, ofInt_small (by omega) (by omega)]
  rw [Int.bmod_def]
  omega

end BtcLean.Impl.ISA.RV64.Chain
