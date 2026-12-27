import BtcLean.Impl.ISA.X86.Wide.Divide

/-!
  # Signed remainders in Go code on x86-64

  The compiler tests a divisor against zero and minus one in front of a
  division. Minus one would raise an exception for the least number.

  Checked claims:
  * `divisor_some`, `divisor_plain`: a positive number of 31 bits is neither
    zero nor minus one.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.ISA.X86.Wide

variable {b : Nat}

/-- The divisor is not zero. -/
theorem divisor_some (small : b < 2 ^ 31) (pos : 0 < b) : BitVec.ofNat 32 b ≠ 0#32 :=
  (divisor_small (a := 0) small pos).1

/-- The divisor is not minus one. -/
theorem divisor_plain (small : b < 2 ^ 31) : BitVec.ofNat 32 b ≠ 4294967295#32 := fun eq => by
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at this
  omega

end BtcLean.Impl.ISA.X86.Go
