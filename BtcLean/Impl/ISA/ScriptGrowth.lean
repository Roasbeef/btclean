import Mathlib.Tactic.NormNum

/-!
  # The growth policy of Core's script buffers

  A script that outgrows its buffer gets half as much again as it needs.
  So the number of requests is logarithmic in the length of the script.

  Checked claims:
  * Each growth uses up one of the counted requests.
  * Eighteen growth steps are enough for every script code that the
    interpreter accepts.
-/

namespace BtcLean.Impl.ISA

variable {n total cap steps : Nat}

/-- The capacity requested for `n` bytes. -/
def slack (n : Nat) : Nat := n / 2 + n

/-- Enough requests remain for a script of the given length. Each growth
multiplies the capacity by at least three halves. -/
def GrowthLeft (total cap steps : Nat) : Prop := total * 2 ^ steps ≤ max cap 28 * 3 ^ steps

/-- The result may still have to grow, so a request remains. -/
theorem GrowthLeft.some (h : GrowthLeft total cap steps) (more : max cap 28 < total) :
    ∃ rest, steps = rest + 1 := by
  cases steps with
  | zero => simp [GrowthLeft] at h; omega
  | succ rest => exact ⟨rest, rfl⟩

/-- One growth uses one request. -/
theorem GrowthLeft.next (h : GrowthLeft total cap (steps + 1)) (more : max cap 28 < n) :
    GrowthLeft total (slack n) steps := by
  unfold GrowthLeft at *
  have grown : 3 * max cap 28 ≤ 2 * max (slack n) 28 := by unfold slack; omega
  have step := Nat.mul_le_mul_right (3 ^ steps) grown
  rw [pow_succ, pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  rw [Nat.mul_assoc, Nat.mul_assoc] at step
  omega

/-- Eighteen requests are enough for 32,768 bytes. -/
theorem growthLeft_start (small : total ≤ 32768) : GrowthLeft total 0 18 := by
  unfold GrowthLeft
  norm_num
  omega

end BtcLean.Impl.ISA
