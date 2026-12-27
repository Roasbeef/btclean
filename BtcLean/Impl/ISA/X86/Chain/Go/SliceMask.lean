import BtcLean.Impl.ISA.RV64.Chain.Go.SliceStep

/-!
  # The mask of a slice expression on x86-64

  Go computes the pointer of a slice without a branch. A mask turns the offset into zero
  if nothing of the capacity is left, because the pointer would then leave the object.

  Checked claims:
  * `mask_kept`, `kept_mask`: the mask keeps the offset if something is left.
  * `mask_eight`: the same for the offset 8 in a register of 32 bits.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (ones_negative)
open BtcLean.Impl.ISA.Symbolic

/-- The offset `x` if `j` bytes of the capacity are left. -/
theorem mask_kept {x : Word} {j : Nat} (pos : 0 < j) (small : j < 2 ^ 63) :
    BitVec.sshiftRight (-BitVec.ofNat 64 j) 63 &&& x = x := by
  have ones := ones_negative pos small
  rw [BitVec.zero_sub] at ones
  rw [ones, BitVec.allOnes_and]

/-- The same with the operands in the other order. -/
theorem kept_mask {x : Word} {j : Nat} (pos : 0 < j) (small : j < 2 ^ 63) :
    x &&& BitVec.sshiftRight (-BitVec.ofNat 64 j) 63 = x :=
  (BitVec.and_comm _ _).trans (mask_kept pos small)

/-- The offset 8 in a register of 32 bits. -/
theorem mask_eight {j : Nat} (pos : 0 < j) (small : j < 2 ^ 63) :
    BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.sshiftRight (-BitVec.ofNat 64 j) 63) &&& 8#32) = 8#64 := by
  have ones := ones_negative pos small
  rw [BitVec.zero_sub] at ones
  rw [ones]
  decide

end BtcLean.Impl.ISA.X86.Go
