import Mathlib.Data.Nat.Log
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateBuckets.Site

/-!
# Room for the growth of the bucket array of a coin cache

The array of a coin cache doubles from time to time. A caller of the cache does not want to know
when this happens. So the room of a cache includes a reserve for all arrays that it may request
later. The reserve becomes smaller with each larger array.

Checked claims:

* `reserve_grows`: the reserve pays for a new array.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

/-- The reserve of a cache with `n` buckets. The number of buckets is at most `2 ^ 25`. -/
def reserve (n : Nat) : Nat := 8 * (26 - Nat.log 2 n) + (2 ^ 25 - n) / 4096

variable {c n : Nat}

/-- The reserve of the smaller array pays for the larger one. -/
theorem reserve_grows (some : 0 < c) (double : 2 * c ≤ n) (few : n ≤ 2 ^ 25) :
    arrayCost n + reserve n ≤ reserve c := by
  have one : Nat.log 2 c + 1 ≤ Nat.log 2 n := by
    rw [← Nat.log_mul_base (by omega) (by omega)]
    exact Nat.log_mono_right (by omega)
  have two : Nat.log 2 n < 26 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have cost : arrayCost n ≤ 6 + n / 8192 := by
    unfold arrayCost units
    split <;> omega
  unfold reserve
  omega

end BtcLean.Impl.ISA.RV64.Chain
