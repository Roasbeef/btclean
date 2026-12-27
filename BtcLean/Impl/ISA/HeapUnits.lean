import Mathlib.Tactic.NormNum

/-!
  # How a large request uses up the counted room

  The storage contract counts the requests that still succeed. A request
  for a large block counts as several, one for each 64 KiB. So the count also
  bounds the memory that the requests need together.

  Checked claims:
  * A request for at most 56 KiB counts as one.
  * A larger request counts as at most two more than its size in units of
    64 KiB.
-/

namespace BtcLean.Impl.ISA

variable {n k : Nat}

/-- The size of the largest request, 256 MiB. -/
def largeLimit : Nat := 268435456

/-- The part of the counted room that a request for `n` bytes uses up. -/
def units (n : Nat) : Nat := (n + 8191) / 65536 + 1

/-- A small request counts as one. -/
theorem units_one (le : n ≤ 57344) : units n = 1 := by
  unfold units
  omega

/-- The count is close to the size in units of 64 KiB. -/
theorem units_le : units n ≤ n / 65536 + 2 := by
  unfold units
  omega

/-- A larger request does not count less. -/
theorem units_mono (le : k ≤ n) : units k ≤ units n := by
  unfold units
  omega

end BtcLean.Impl.ISA
