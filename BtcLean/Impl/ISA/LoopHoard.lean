import BtcLean.Impl.ISA.LoopJob

/-!
  # The heap that a tapscript reserves for conditionals and signature checks

  A tapscript has no limit on its size, so it can have millions of opcodes. Two
  kinds of opcodes can take much heap. OP_IF moves the open conditionals to a
  longer array when the array is full, and a signature check hashes the annex.
  But the array grows by a quarter or more each time, and each signature check
  lowers the budget of the input by 50. So the loop does not count the most
  expensive opcode for each byte of the script. It counts a small amount for
  each byte, and it reserves an amount for the longest array and for the budget.

  Legacy scripts and version-zero scripts are short, and they reserve nothing.

  Checked claims:
  * A lower budget and a longer array need no larger reserve.
  * The reserve pays for a longer array and for a signature check.
-/

namespace BtcLean.Impl.ISA.Loop

/-- The fee for an opcode and the reserve `grow` for each new word pay for each longer array of
the open conditionals in a script of `len` bytes, and for one error. A longer array has a quarter
more words or more. -/
def PaysGrowth (H : GoHeap) (len grow fee : Nat) : Prop :=
  ∀ n k, n ≤ len → n + 1 ≤ k → 5 * n ≤ 4 * k → k ≤ 2 * n + 1024 →
    H.charge 24 + H.charge (8 * k) ≤ fee + grow * (k - n)

/-- The reserve for each new word. Only a tapscript has one. -/
def Job.growth (j : Job) : Nat := if j.ctx.sigVersion = .tapscript then j.grow else 0

/-- The reserve for each signature check. Only a tapscript has one. -/
def Job.signing (j : Job) : Nat := if j.ctx.sigVersion = .tapscript then j.sign else 0

/-- What the loop reserves if the budget is `weight` and the array of the open conditionals has
`room` words. One more signature check than the budget allows is included. -/
def Job.hoard (j : Job) (weight : Int) (room : Nat) : Nat :=
  j.growth * (2 * j.ctx.script.length + 1024 - room) + j.signing * (weight.toNat / 50 + 1)

variable {j : Job} {weight : Int} {n k : Nat}

/-- Other scripts have no reserve for a new word. -/
theorem Job.growth_other (other : j.ctx.sigVersion ≠ .tapscript) : j.growth = 0 :=
  ite_eq_right other

/-- Other scripts reserve nothing. -/
theorem Job.hoard_other (other : j.ctx.sigVersion ≠ .tapscript) : j.hoard weight n = 0 := by
  rw [Job.hoard, Job.growth_other other, Job.signing, ite_eq_right other, Nat.zero_mul,
    Nat.zero_mul]

/-- What a tapscript of `size` bytes with the budget `weight` reserves at its start. -/
def Job.reserve (j : Job) (size weight : Nat) : Nat :=
  j.grow * (2 * size + 1024) + j.sign * (weight / 50 + 1)

/-- The reserve at the start is enough for every array of the open conditionals. -/
theorem Job.hoard_reserve {weight : Nat} :
    j.hoard weight n ≤ j.reserve j.ctx.script.length weight := by
  have grow : j.growth ≤ j.grow := by
    unfold Job.growth
    split <;> omega
  have sign : j.signing ≤ j.sign := by
    unfold Job.signing
    split <;> omega
  exact Nat.add_le_add (Nat.mul_le_mul grow (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ sign)

/-- The reserve pays for a longer array. -/
theorem Job.hoard_grow (le : n ≤ k) (small : k ≤ 2 * j.ctx.script.length + 1024) :
    j.hoard weight k + j.growth * (k - n) = j.hoard weight n := by
  unfold Job.hoard
  have : 2 * j.ctx.script.length + 1024 - n =
      (2 * j.ctx.script.length + 1024 - k) + (k - n) := by omega
  rw [this, Nat.mul_add j.growth]
  omega

/-- The reserve pays for a signature check. -/
theorem Job.hoard_sign (left : 50 ≤ weight) :
    j.hoard (weight - 50) n + j.signing = j.hoard weight n := by
  unfold Job.hoard
  have : weight.toNat / 50 + 1 = ((weight - 50).toNat / 50 + 1) + 1 := by omega
  rw [this, Nat.mul_add j.signing (_ + 1), Nat.mul_one]
  omega

/-- A signature check lowers the budget only if the signature is not empty. Then the reserve pays
for the check. -/
theorem Job.hoard_check {sig : List UInt8} (left : sig = [] ∨ 50 ≤ weight) :
    j.hoard (if sig = [] then weight else weight - 50) n + (if sig = [] then 0 else j.signing) =
      j.hoard weight n := by
  by_cases empty : sig = []
  · rw [ite_eq_left empty, ite_eq_left empty, Nat.add_zero]
  · rw [ite_eq_right empty, ite_eq_right empty, Job.hoard_sign (left.resolve_left empty)]

/-- There is always a reserve for one signature check. -/
theorem Job.signing_hoard {sig : List UInt8} :
    (if sig = [] then 0 else j.signing) ≤ j.hoard weight n := by
  unfold Job.hoard
  rw [Nat.mul_add, Nat.mul_one]
  split <;> omega

end BtcLean.Impl.ISA.Loop
