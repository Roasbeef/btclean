import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # Scaled indices on x86-64

  The proofs for both machines state the places in a slice of pointers in the same way. An
  x86-64 address has the index shifted by three bits.

  Checked claims:
  * `index_eight`: the shifted index is eight times the index.
  * `index_outpoint`: the shifted sum is 36 times the index.
  * `outpoint_before`: the same for the place before.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.ISA.Symbolic

/-- An index into a slice of words. -/
theorem index_eight (i : Nat) : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
  exact (shift_left i 3).trans (congrArg _ (Nat.mul_comm ..))

/-- An index into a slice of outpoints, which have 36 bytes each. -/
theorem index_outpoint (i : Nat) : (BitVec.ofNat 64 i + BitVec.ofNat 64 i <<< 3) <<< 2 =
    BitVec.ofNat 64 (36 * i) := by
  rw [shift_left i 3, ← BitVec.ofNat_add, shift_left _ 2]
  exact congrArg _ (by omega)

/-- The program has counted one more outpoint and subtracts its size. -/
theorem outpoint_before (i : Nat) :
    (BitVec.ofNat 64 (i + 1) + BitVec.ofNat 64 (i + 1) <<< 3) <<< 2 + 18446744073709551580#64 =
      BitVec.ofNat 64 (36 * i) := by
  rw [index_outpoint, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 36 + 18446744073709551580#64 = 0#64 by rfl, BitVec.add_zero]

end BtcLean.Impl.ISA.X86.Go
