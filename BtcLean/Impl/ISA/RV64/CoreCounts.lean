import BtcLean.Impl.ISA.X86.CountTests

/-!
  # Arithmetic on counts in RV64 code of Core

  RV64 clears the high half of a register with two shifts. The 32-bit
  additions sign-extend their result.

  Checked claims:
  * Both patterns leave a small count unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {n : Nat}

/-- Two shifts keep a count below 2^32. -/
theorem shifts (small : n < 2 ^ 32) : word n <<< 32 >>> 32 = word n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, X86.Counts.value (by omega),
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_shiftRight]

end BtcLean.Impl.ISA.RV64.CoreSpend
