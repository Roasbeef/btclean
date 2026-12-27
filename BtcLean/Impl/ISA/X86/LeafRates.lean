/-!
  # How the heap for a tapscript is counted on x86-64

  One bound for every opcode of a tapscript would be too large for a long script, because a
  signature check hashes the whole annex again. The budget of the tapscript limits the number of
  these checks, and the array of the open conditionals grows by a quarter or more at a time.
  Therefore the bound for one opcode is small, and there is a reserve for the signature checks and
  for the new words of the array.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

/-- The bounds for the heap that a tapscript takes. -/
structure Rates where
  /-- One opcode, without an error that it returns. -/
  base : Nat
  /-- One byte of the script. -/
  fee : Nat
  /-- One new word for the open conditionals. -/
  grow : Nat
  /-- One signature check. -/
  sign : Nat

/-- The reserve for a tapscript of `size` bytes with the budget `weight`. -/
def Rates.reserve (R : Rates) (size weight : Nat) : Nat :=
  R.grow * (2 * size + 1024) + R.sign * (weight / 50 + 1)

end BtcLean.Impl.ISA.X86.WitnessTree
