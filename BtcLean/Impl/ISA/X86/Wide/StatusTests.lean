import BtcLean.Impl.ISA.X86.Wide.Status

/-!
  # Conditions after arithmetic instructions

  A branch reads a condition code. These rules turn the code into a statement
  about the operands of the instruction that set the flags.

  Checked claims:
  * After a subtraction or comparison the codes are the unsigned and signed
    comparisons of the operands.
  * After an addition the codes are the carry, a sum of zero and the sign of
    the sum. The sign needs a sum without signed overflow.
  * After a bit operation the codes compare the result with zero.
-/

namespace BtcLean.Impl.ISA.X86.Wide

variable {n : Nat} {x y r : BitVec n} {c : Bool} {f : Status}

private theorem Status.easy (f : Status) :
    f.record.test 2 = some f.carry ∧ f.record.test 3 = some (!f.carry) ∧
    f.record.test 4 = some f.zero ∧ f.record.test 5 = some (!f.zero) ∧
    f.record.test 6 = some (f.carry || f.zero) ∧
    f.record.test 7 = some (!(f.carry || f.zero)) := by
  obtain ⟨c, z, s, o⟩ := f
  cases c <;> cases z <;> cases s <;> cases o <;> decide

private theorem Status.signs (f : Status) (real : f.zero = true → f.sign = false)
    (plain : f.overflow = false ∧ (f.zero = true → f.carry = false) ∨
      f.overflow = true ∧ f.zero = false ∧ f.carry = f.sign) :
    f.record.test 8 = some f.sign ∧ f.record.test 9 = some (!f.sign) ∧
    f.record.test 12 = some (f.sign != f.overflow) ∧
    f.record.test 13 = some (f.sign == f.overflow) ∧
    f.record.test 14 = some (f.zero || f.sign != f.overflow) ∧
    f.record.test 15 = some (!(f.zero || f.sign != f.overflow)) := by
  obtain ⟨c, z, s, o⟩ := f
  revert real plain
  cases c <;> cases z <;> cases s <;> cases o <;> decide

private theorem Status.open (f : Status) (real : f.zero = true → f.sign = false)
    (odd : f.zero = true ∧ (f.carry = true ∨ f.overflow = true) ∨
      f.overflow = true ∧ f.carry ≠ f.sign) :
    f.record.test 8 = none ∧ f.record.test 9 = none := by
  obtain ⟨c, z, s, o⟩ := f
  revert real odd
  cases c <;> cases z <;> cases s <;> cases o <;> decide

private theorem near {d p : Int} (low : -p ≤ d) (high : d < p) :
    d.bmod p.toNat = d ∨ d.bmod p.toNat = d - p ∨ d.bmod p.toNat = d + p := by
  have pos : 0 < p := by omega
  have cast : (p.toNat : Int) = p := Int.toNat_of_nonneg pos.le
  rw [Int.bmod, cast]
  rcases Int.lt_or_le d 0 with neg | nonneg
  · have : d % p = d + p := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]
    split_ifs <;> omega
  · rw [Int.emod_eq_of_lt nonneg high]
    split_ifs <;> omega

private theorem facts (x : BitVec n) : ∃ p : Int, p = 2 ^ n ∧ (2 ^ n : Nat) = p ∧ 0 < p ∧
    -p ≤ 2 * x.toInt ∧ 2 * x.toInt < p ∧ (x.toNat : Int) < p ∧
      ((0 ≤ x.toInt ∧ (x.toNat : Int) = x.toInt) ∨
        (x.toInt < 0 ∧ (x.toNat : Int) = x.toInt + p)) := by
  refine ⟨2 ^ n, rfl, by push_cast; rfl, by positivity, BitVec.le_two_mul_toInt,
    BitVec.two_mul_toInt_lt, by exact_mod_cast x.isLt, ?_⟩
  have cast : ((2 ^ n : Nat) : Int) = 2 ^ n := by push_cast; rfl
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond, ← cast]
  split_ifs <;> omega

private theorem toInt_near {d : Int} (r : BitVec n) (eq : r.toInt = d.bmod (2 ^ n))
    (low : -(2 ^ n : Int) ≤ d) (high : d < 2 ^ n) :
    r.toInt = d ∨ r.toInt = d - 2 ^ n ∨ r.toInt = d + 2 ^ n := by
  have := near low high
  rw [eq]
  rwa [show ((2 : Int) ^ n).toNat = 2 ^ n from by
    rw [show ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) by push_cast; rfl, Int.toNat_natCast]] at this

private theorem zero_iff (x y : BitVec n) : (x - y == 0#n) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj]
  exact ⟨fun h => by
    have := congrArg (· + y) h
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this,
    fun h => by rw [h, BitVec.sub_self]⟩

/-- The conditions after a comparison of `x` with `y`. -/
theorem minus_tests (x y : BitVec n) :
    (minus x y).test 2 = some (decide (x.toNat < y.toNat)) ∧
    (minus x y).test 3 = some (decide (y.toNat ≤ x.toNat)) ∧
    (minus x y).test 4 = some (decide (x = y)) ∧
    (minus x y).test 5 = some (decide (x ≠ y)) ∧
    (minus x y).test 6 = some (decide (x.toNat ≤ y.toNat)) ∧
    (minus x y).test 7 = some (decide (y.toNat < x.toNat)) ∧
    (minus x y).test 8 = some (decide ((x - y).toInt < 0)) ∧
    (minus x y).test 9 = some (decide (0 ≤ (x - y).toInt)) ∧
    (minus x y).test 12 = some (decide (x.toInt < y.toInt)) ∧
    (minus x y).test 13 = some (decide (y.toInt ≤ x.toInt)) ∧
    (minus x y).test 14 = some (decide (x.toInt ≤ y.toInt)) ∧
    (minus x y).test 15 = some (decide (y.toInt < x.toInt)) := by
  have flags : difference x y false = ⟨decide (x.toNat < y.toNat), decide (x.toNat = y.toNat),
      decide ((x - y).toInt < 0), decide ((x - y).toInt ≠ x.toInt - y.toInt)⟩ := by
    simp only [difference, Bool.toNat_false, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.add_zero,
      Int.sub_zero, zero_iff, ne_eq, decide_not, bne, Int.cast_ofNat_Int]
    rfl
  obtain ⟨p, hp, _, pos, x1, x2, x4, x3⟩ := facts x
  obtain ⟨_, rfl, _, _, y1, y2, y4, y3⟩ := facts y
  rw [← hp] at y1 y2 y3 y4
  obtain ⟨_, rfl, _, _, r1, r2, _, _⟩ := facts (x - y)
  rw [← hp] at r1 r2
  have r3 := toInt_near (x - y) BitVec.toInt_sub (by omega) (by omega)
  rw [← hp] at r3
  clear * - flags pos x1 x2 x3 x4 y1 y2 y3 y4 r1 r2 r3
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := (difference x y false).easy
  obtain ⟨h8, h9, h12, h13, h14, h15⟩ := (difference x y false).signs (by
    rw [flags]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega) (by
    rw [flags]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide]
    omega)
  simp only [minus, ← BitVec.toNat_inj, ne_eq]
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, h14, h15, flags]
  simp only [Option.some.injEq, ← decide_not, ← Bool.decide_or, bne, beq_eq_decide,
    decide_eq_decide, true_and]
  omega

/-- The conditions after a bit operation with the result `r`. -/
theorem bits_tests (r : BitVec n) :
    (bits r).test 2 = some false ∧ (bits r).test 3 = some true ∧
    (bits r).test 4 = some (decide (r = 0)) ∧ (bits r).test 5 = some (decide (r ≠ 0)) ∧
    (bits r).test 6 = some (decide (r = 0)) ∧ (bits r).test 7 = some (decide (r ≠ 0)) ∧
    (bits r).test 8 = some (decide (r.toInt < 0)) ∧ (bits r).test 9 = some (decide (0 ≤ r.toInt)) ∧
    (bits r).test 12 = some (decide (r.toInt < 0)) ∧
    (bits r).test 13 = some (decide (0 ≤ r.toInt)) ∧
    (bits r).test 14 = some (decide (r.toInt ≤ 0)) ∧
    (bits r).test 15 = some (decide (0 < r.toInt)) := by
  have zero : r = 0 ↔ r.toInt = 0 := by rw [← BitVec.toInt_inj]; simp
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := (logical r).easy
  obtain ⟨h8, h9, h12, h13, h14, h15⟩ := (logical r).signs (by
    simp only [logical, beq_iff_eq, decide_eq_false_iff_not, zero]
    omega) (.inl ⟨rfl, fun _ => rfl⟩)
  simp only [bits, zero, ne_eq]
  rw [h2, h3, h4, h5, h6, h7, h8, h9, h12, h13, h14, h15]
  simp only [logical, Option.some.injEq, ← decide_not, ← Bool.decide_or, bne, beq_eq_decide, zero,
    decide_eq_decide, true_and, Bool.false_or, Bool.not_false, decide_eq_false_iff_not]
  omega

/-- The sum of `x` and `y` keeps its sign: there is no signed overflow, and a
sum of zero has no carry. -/
def Plain (x y : BitVec n) : Prop :=
  (x + y).toInt = x.toInt + y.toInt ∧ (x + y = 0 → x.toNat + y.toNat < 2 ^ n)

/-- A decision for `Plain`. -/
instance instDecidablePlain (x y : BitVec n) : Decidable (Plain x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The carry and the zero flag after an addition with carry. -/
theorem plus_carry_tests (x y : BitVec n) (c : Bool) :
    (plus x y c).test 2 = some (decide (2 ^ n ≤ x.toNat + y.toNat + c.toNat)) ∧
    (plus x y c).test 3 = some (decide (x.toNat + y.toNat + c.toNat < 2 ^ n)) ∧
    (plus x y c).test 4 = some (decide (x + y + BitVec.ofNat n c.toNat = 0)) ∧
    (plus x y c).test 5 = some (decide (x + y + BitVec.ofNat n c.toNat ≠ 0)) := by
  obtain ⟨h2, h3, h4, h5, _, _⟩ := (sum x y c).easy
  simp only [plus]
  rw [h2, h3, h4, h5]
  simp only [sum, ← decide_not, beq_eq_decide, not_le, ne_eq, and_self]

/-- The conditions after an addition. -/
theorem plus_tests (x y : BitVec n) :
    (plus x y false).test 2 = some (decide (2 ^ n ≤ x.toNat + y.toNat)) ∧
    (plus x y false).test 3 = some (decide (x.toNat + y.toNat < 2 ^ n)) ∧
    (plus x y false).test 4 = some (decide (x + y = 0)) ∧
    (plus x y false).test 5 = some (decide (x + y ≠ 0)) ∧
    (plus x y false).test 8 = (if Plain x y then some (decide ((x + y).toInt < 0)) else none) ∧
    (plus x y false).test 9 = (if Plain x y then some (decide (0 ≤ (x + y).toInt)) else none) := by
  obtain ⟨h2, h3, h4, h5⟩ := plus_carry_tests x y false
  simp only [Bool.toNat_false, Nat.add_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    at h2 h3 h4 h5
  refine ⟨h2, h3, h4, h5, ?_⟩
  have zero : x + y = 0#n ↔ (x + y).toInt = 0 := by rw [← BitVec.toInt_inj]; simp
  obtain ⟨p, hp, hp', pos, x1, x2, x4, x3⟩ := facts x
  obtain ⟨_, rfl, _, _, y1, y2, y4, y3⟩ := facts y
  rw [← hp] at y1 y2 y3 y4
  obtain ⟨_, rfl, _, _, r1, r2, r4, r5⟩ := facts (x + y)
  rw [← hp] at r1 r2 r4 r5
  have r3 := toInt_near (x + y) (BitVec.toInt_add x y) (by omega) (by omega)
  rw [← hp] at r3
  have flags : sum x y false = ⟨decide (2 ^ n ≤ x.toNat + y.toNat), decide ((x + y).toInt = 0),
      decide ((x + y).toInt < 0), decide ((x + y).toInt ≠ x.toInt + y.toInt)⟩ := by
    simp only [sum, Bool.toNat_false, BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero,
      Int.add_zero, ne_eq, decide_not, bne, Int.cast_ofNat_Int, beq_eq_decide, zero]
  have real : (sum x y false).zero = true → (sum x y false).sign = false := by
    rw [flags]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  simp only [plus, Plain, BitVec.ofNat_eq_ofNat, zero]
  split
  · obtain ⟨h8, h9, _⟩ := (sum x y false).signs real (by
      rw [flags]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide]
      omega)
    rw [h8, h9, flags]
    simp only [← decide_not, not_lt, and_self]
  · refine (sum x y false).open real ?_
    rw [flags]
    simp only [decide_eq_true_eq, ne_eq, decide_eq_decide]
    omega

/-- The carry and the zero flag after a subtraction with borrow. -/
theorem borrow_tests (x y : BitVec n) (c : Bool) :
    (borrow x y c).test 2 = some (decide (x.toNat < y.toNat + c.toNat)) ∧
    (borrow x y c).test 3 = some (decide (y.toNat + c.toNat ≤ x.toNat)) ∧
    (borrow x y c).test 4 = some (decide (x - y - BitVec.ofNat n c.toNat = 0)) ∧
    (borrow x y c).test 5 = some (decide (x - y - BitVec.ofNat n c.toNat ≠ 0)) := by
  obtain ⟨h2, h3, h4, h5, _, _⟩ := (difference x y c).easy
  simp only [borrow]
  rw [h2, h3, h4, h5]
  simp only [difference, ← decide_not, beq_eq_decide, not_lt, ne_eq, and_self]

end BtcLean.Impl.ISA.X86.Wide
