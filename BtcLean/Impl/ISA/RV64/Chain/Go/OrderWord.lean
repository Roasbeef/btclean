import Mathlib.Data.Int.Order.Basic

/-!
  # The result of a comparison in Go

  Functions such as `(*Int).Cmp` return -1, 0 or 1.

  Checked claims:
  * The sign of the result gives the order of the two numbers.
-/

namespace BtcLean.Impl.ISA.RV64.Go

/-- The word -1, 0 or 1 if `x` is below `y`, equal or above. -/
def orderWord (x y : Int) : BitVec 64 := if x < y then -1#64 else if x = y then 0#64 else 1#64

/-- A positive result means that the first number is larger. -/
theorem orderWord_pos (x y : Int) : 0 < (orderWord x y).toInt ↔ y < x := by
  unfold orderWord
  split_ifs with less same
  · exact iff_of_false (by decide) (by omega)
  · exact iff_of_false (by decide) (by omega)
  · exact iff_of_true (by decide) (by omega)

/-- A negative result means that the first number is smaller. -/
theorem orderWord_neg (x y : Int) : (orderWord x y).toInt < 0 ↔ x < y := by
  unfold orderWord
  split_ifs with less same
  · exact iff_of_true (by decide) less
  · exact iff_of_false (by decide) less
  · exact iff_of_false (by decide) less

end BtcLean.Impl.ISA.RV64.Go
