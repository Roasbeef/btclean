import BtcLean.Impl.ISA.RV64.WideMachine

/-!
  # Small integers in 64-bit registers

  Compiled code keeps a 32-bit integer in a register that repeats its sign.
  A proof about sizes, heights and offsets speaks of natural numbers. These
  rules move between the two views.

  Checked claims:
  * Narrowing undoes both extensions.
  * A small number has the same value as a signed and as an unsigned word.
  * Division of small numbers is division of natural numbers.
  * The difference of two small numbers keeps its sign in 32 bits.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.ISA.RV64.Wide (quotient remainder)

/-- Narrowing undoes the extension by the sign. -/
theorem narrow_signed (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  ext i h
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [h, show i < 64 by omega]

/-- Narrowing undoes the extension by zeros. -/
theorem narrow_wide (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp

/-- The sum of two literals. The kernel compares the results as numbers. -/
theorem add_literals {a b c : Nat} (h : Nat.beq ((a + b) % 2 ^ 64) c = true) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  rw [← Nat.eq_of_beq_eq_true h, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

/-- The difference of two literals. -/
theorem sub_literals {a b c : Nat} (h : Nat.beq ((a + (2 ^ 64 - b % 2 ^ 64)) % 2 ^ 64) c = true) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 c := by
  rw [← Nat.eq_of_beq_eq_true h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_mod]
  omega

open Lean Meta in
private def literals (rule : Name) (f : Nat → Nat → Nat) (a b : Expr) : MetaM Simp.Step := do
  let_expr BitVec.ofNat n a := a | return .continue
  let_expr BitVec.ofNat _ b := b | return .continue
  let (some 64, some x, some y) := (← getNatValue? n, ← getNatValue? a, ← getNatValue? b)
    | return .continue
  let z := mkNatLit (f x y)
  let truth := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  return .done { expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) z
                 proof? := some (mkAppN (mkConst rule) #[mkNatLit x, mkNatLit y, z, truth]) }

/-- Add two literal words. -/
simproc_decl addLiterals ((_ + _ : BitVec 64)) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ a b := e | return .continue
  literals ``add_literals (fun a b => (a + b) % 2 ^ 64) a b

/-- Subtract two literal words. -/
simproc_decl subLiterals ((_ - _ : BitVec 64)) := fun e => do
  let_expr HSub.hSub _ _ _ _ a b := e | return .continue
  literals ``sub_literals (fun a b => (a + (2 ^ 64 - b % 2 ^ 64)) % 2 ^ 64) a b

/-- Subtracting a literal is adding its negative. -/
theorem sub_literal (x : BitVec 64) {b c : Nat} (h : Nat.beq ((b + c) % 2 ^ 64) 0 = true) :
    x - BitVec.ofNat 64 b = x + BitVec.ofNat 64 c := by
  have := Nat.eq_of_beq_eq_true h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

open Lean Meta in
/-- Write the subtraction of a literal as an addition. -/
simproc_decl subLiteral ((_ - _ : BitVec 64)) := fun e => do
  let_expr HSub.hSub _ _ _ _ x b := e | return .continue
  if x.isAppOf ``BitVec.ofNat then return .continue
  let_expr BitVec.ofNat n b := b | return .continue
  let (some 64, some k) := (← getNatValue? n, ← getNatValue? b) | return .continue
  let c := (2 ^ 64 - k % 2 ^ 64) % 2 ^ 64
  let truth := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let expr ← mkAppM ``HAdd.hAdd #[x, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit c)]
  return .visit { expr
                  proof? := some (mkAppN (mkConst ``sub_literal)
                    #[x, mkNatLit k, mkNatLit c, truth]) }

/-- Clearing the lowest bit of an even address changes nothing. -/
theorem even_target (x : BitVec 64) (even : x.toNat % 2 = 0) :
    x &&& 18446744073709551614#64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases i with _ | i
  · rw [Nat.testBit_zero, Nat.testBit_zero, even]
    rfl
  · by_cases lt : i + 1 < 64
    · have all : ∀ j < 63, (18446744073709551614#64).toNat.testBit (j + 1) = true := by decide
      rw [all i (by omega), Bool.and_true]
    · rw [Nat.testBit_lt_two_pow
        (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl

/-- The unsigned value of a register that repeats the sign of 32 bits. -/
theorem toNat_signed (x : BitVec 32) :
    (x.signExtend 64).toNat = if x.toNat < 2 ^ 31 then x.toNat else 2 ^ 64 - 2 ^ 32 + x.toNat := by
  have := x.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.msb_eq_decide]
  by_cases low : x.toNat < 2 ^ 31
  · rw [ite_eq_left low, decide_eq_false (by omega), ite_eq_right (by decide)]
    omega
  · rw [ite_eq_right low, decide_eq_true (by omega), ite_eq_left rfl]
    omega

/-- Extending the sign keeps the unsigned order. -/
theorem signed_lt (x y : BitVec 32) :
    (x.signExtend 64).toNat < (y.signExtend 64).toNat ↔ x.toNat < y.toNat := by
  have := x.isLt
  have := y.isLt
  rw [toNat_signed, toNat_signed]
  split_ifs <;> omega

variable {a b : Nat}

/-- One word of 32 bits further down in an array. -/
theorem down_four (i : Nat) :
    BitVec.ofNat 64 (4 * (i + 1)) + 18446744073709551612#64 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_succ]
  omega

/-- One word further up. -/
theorem step_up (k i : Nat) :
    BitVec.ofNat 64 (k * i) + BitVec.ofNat 64 k = BitVec.ofNat 64 (k * (i + 1)) := by
  rw [← BitVec.ofNat_add, Nat.mul_succ]

/-- Counting up in 32 bits. -/
theorem count_up (h : a + b < 2 ^ 31) :
    ((BitVec.ofNat 64 a + BitVec.ofNat 64 b).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (a + b) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  split_ifs <;> omega

/-- The amount of a shift of 32-bit words. -/
theorem shift_amount (h : a < 32) : (BitVec.ofNat 64 a &&& 31#64).toNat = a := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 5).trans (by omega)

/-- The number of whole words in a number of bits. -/
theorem word_index (x : BitVec 64) : (x.setWidth 32 >>> 5).signExtend 64 =
    BitVec.ofNat 64 ((x.setWidth 32).toNat / 32) := by
  have := (x.setWidth 32).isLt
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  split_ifs <;> omega

/-- The number of remaining bits. -/
theorem bit_index (x : BitVec 64) :
    x &&& 31#64 = BitVec.ofNat 64 ((x.setWidth 32).toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  refine (Nat.and_two_pow_sub_one_eq_mod _ 5).trans ?_
  omega

/-- The number of bits that a shift moves to the next word. -/
theorem bits_left (h : a ≤ b) (small : b < 2 ^ 31) :
    ((BitVec.ofNat 64 b - BitVec.ofNat 64 a).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (b - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split_ifs <;> omega

/-- A number times four. -/
theorem shift_two (a : Nat) : BitVec.ofNat 64 a <<< 2 = BitVec.ofNat 64 (4 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The value of a small number. -/
theorem toNat_small (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Small numbers are equal if their words are. -/
theorem ofNat_same (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj, toNat_small ha, toNat_small hb]

/-- The upper half of a word. -/
theorem upper_half (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> 32 = BitVec.ofNat 64 (a / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small h, toNat_small (by omega)]

/-- The lower half of a word. -/
theorem lower_half (x : BitVec 64) :
    x <<< 32 >>> 32 = BitVec.ofNat 64 (x.setWidth 32).toNat := by
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  omega

/-- The value of a small number in 32 bits. -/
theorem toNat_small32 (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The signed value of a small number. -/
theorem toInt_small (h : a < 2 ^ 63) : (BitVec.ofNat 64 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_cond, toNat_small (by omega), ite_eq_left (by omega)]

/-- The signed value of a small number in 32 bits. -/
theorem toInt_small32 (h : a < 2 ^ 31) : (BitVec.ofNat 32 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_cond, toNat_small32 (by omega), ite_eq_left (by omega)]

/-- Narrowing a number. -/
theorem narrow_ofNat (a : Nat) : (BitVec.ofNat 64 a).setWidth 32 = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Extending a small number by its sign. -/
theorem signed_small (h : a < 2 ^ 31) :
    (BitVec.ofNat 32 a).signExtend 64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), toInt_small32 h, toInt_small (by omega)]

/-- Extending a small number by zeros. -/
theorem wide_small (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).setWidth 64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_small32 h, BitVec.toNat_ofNat]

/-- Signed division of small numbers. -/
theorem quotient_small (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (pos : 0 < b) :
    quotient true (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = BitVec.ofNat 32 (a / b) := by
  have nonzero : BitVec.ofNat 32 b ≠ 0 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [toNat_small32 (by omega)] at this
    exact absurd this (by simp; omega)
  have small : a / b < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self a b) (by omega)
  rw [quotient, ite_eq_right nonzero, ite_eq_left rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv_of_ne_or_ne, toInt_small32 ha, toInt_small32 hb,
    toInt_small32 (lt_of_le_of_lt (Nat.div_le_self a b) ha)]
  · rfl
  · right
    intro eq
    have := congrArg BitVec.toInt eq
    rw [toInt_small32 hb] at this
    revert this
    simp

/-- Signed division of small numbers in 64 bits. -/
theorem quotient_small64 (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (pos : 0 < b) :
    quotient true (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a / b) := by
  have nonzero : BitVec.ofNat 64 b ≠ 0 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [toNat_small (by omega)] at this
    exact absurd this (by simp; omega)
  rw [quotient, ite_eq_right nonzero, ite_eq_left rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv_of_ne_or_ne, toInt_small ha, toInt_small hb,
    toInt_small (lt_of_le_of_lt (Nat.div_le_self a b) ha)]
  · rfl
  · right
    intro eq
    have := congrArg BitVec.toInt eq
    rw [toInt_small hb] at this
    revert this
    simp

/-- The remainder of small numbers. -/
theorem remainder_small (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    remainder true (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = BitVec.ofNat 32 (a % b) := by
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · rw [Nat.mod_zero]
    rfl
  have nonzero : BitVec.ofNat 32 b ≠ 0 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [toNat_small32 (by omega)] at this
    exact absurd this (by simp; omega)
  rw [remainder, ite_eq_right nonzero, ite_eq_left rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, toInt_small32 ha, toInt_small32 hb,
    toInt_small32 (lt_of_le_of_lt (Nat.mod_le a b) ha)]
  rfl

/-- The remainder of small numbers in 64 bits. -/
theorem remainder_small64 (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    remainder true (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a % b) := by
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · rw [Nat.mod_zero]
    rfl
  have nonzero : BitVec.ofNat 64 b ≠ 0 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [toNat_small (by omega)] at this
    exact absurd this (by simp; omega)
  rw [remainder, ite_eq_right nonzero, ite_eq_left rfl]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_srem, toInt_small ha, toInt_small hb,
    toInt_small (lt_of_le_of_lt (Nat.mod_le a b) ha)]
  rfl

/-- Sign extension loses nothing. -/
theorem signed_same (x y : BitVec 32) : x.signExtend 64 = y.signExtend 64 ↔ x = y :=
  ⟨fun h => by rw [← narrow_signed x, h, narrow_signed], congrArg _⟩

private theorem sub_add (x y z : BitVec 64) : x - y + z = x + z - y := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-y),
    BitVec.add_assoc]

/-- A signed distance in 32 bits. -/
theorem gap_wide (hi : i < 2 ^ 30) (hk : k < 2 ^ 30) :
    ((BitVec.ofNat 64 i - BitVec.ofNat 64 k).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 i - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_setWidth, BitVec.toNat_sub, toNat_small (by omega),
    toNat_small (by omega)]
  split_ifs <;> omega

/-- The next signed distance in 32 bits. -/
theorem gap_next (hi : i + 1 < 2 ^ 30) (hk : k < 2 ^ 30) :
    ((BitVec.ofNat 64 i - BitVec.ofNat 64 k + 1#64).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 k := by
  rw [← gap_wide hi hk, BitVec.ofNat_add]
  congr 2
  exact sub_add _ _ _

/-- The next distance between two words of numbers. -/
theorem gap_four (i k : Nat) :
    BitVec.ofNat 64 (4 * i) - BitVec.ofNat 64 (4 * k) + 4#64 =
      BitVec.ofNat 64 (4 * (i + 1)) - BitVec.ofNat 64 (4 * k) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  exact sub_add _ _ _

/-- A distance that is not negative. -/
theorem gap_ge (le : k ≤ i) : BitVec.ofNat 64 i - BitVec.ofNat 64 k = BitVec.ofNat 64 (i - k) := by
  have : BitVec.ofNat 64 i = BitVec.ofNat 64 (i - k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel le]
  rw [this, BitVec.add_sub_cancel]

/-- The sign of a distance. -/
theorem gap_pos (hi : i < 2 ^ 30) (hk : k < 2 ^ 30) :
    0 < (BitVec.ofNat 64 i - BitVec.ofNat 64 k).toInt ↔ k < i := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, toNat_small (by omega), toNat_small (by omega)]
  split_ifs <;> omega

/-- The distance zero. -/
theorem gap_zero (hi : i < 2 ^ 30) (hk : k < 2 ^ 30) :
    BitVec.ofNat 64 i - BitVec.ofNat 64 k = 0#64 ↔ i = k := by
  rw [← BitVec.toNat_inj, BitVec.toNat_sub, toNat_small (by omega), toNat_small (by omega),
    BitVec.toNat_ofNat]
  omega

/-- Four times a distance below zero. -/
theorem gap_shift (h : k < 2 ^ 29) :
    ((0#64 - BitVec.ofNat 64 k).setWidth 32).signExtend 64 <<< 2 =
      0#64 - BitVec.ofNat 64 (4 * k) := by
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, gap_wide (by decide) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_sub, BitVec.toNat_sub,
    toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]
  omega

/-- Complementing a number. -/
theorem not_small (h : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k ^^^ 18446744073709551615#64 = 0#64 - BitVec.ofNat 64 (k + 1) := by
  have ones : 18446744073709551615#64 = BitVec.allOnes 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_allOnes, BitVec.toNat_ofNat]
  rw [ones, BitVec.xor_allOnes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not, BitVec.toNat_sub, toNat_small (by omega), toNat_small h,
    BitVec.toNat_ofNat]
  omega

/-- The same one step before. -/
theorem gap_shift_not (h : k + 1 < 2 ^ 29) :
    ((BitVec.ofNat 64 k ^^^ 18446744073709551615#64).setWidth 32).signExtend 64 <<< 2 =
      0#64 - BitVec.ofNat 64 (4 * k) + 18446744073709551612#64 := by
  rw [not_small (by omega), gap_shift h, ← sub_literal _ (b := 4) rfl, Nat.mul_succ,
    BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.neg_add,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- Counting down in 32 bits. -/
theorem count_down (h : a < 2 ^ 31) :
    ((BitVec.ofNat 64 (a + 1) + 18446744073709551615#64).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 a := by
  rw [← sub_literal _ (b := 1) rfl, gap_ge (by omega), Nat.add_sub_cancel, narrow_ofNat,
    signed_small h]

/-- 32 times a small number in 32 bits. -/
theorem shift_five (h : a < 2 ^ 26) :
    ((BitVec.ofNat 32 a) <<< 5).signExtend 64 = BitVec.ofNat 64 (32 * a) := by
  rw [← signed_small (by omega)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_small32 (by omega), toNat_small32 (by omega), Nat.shiftLeft_eq]
  omega

/-- The test of one bit of a 32-bit integer. -/
theorem bit_zero (x : BitVec 32) (k : Nat) :
    (x >>> k).signExtend 64 &&& 1#64 = 0#64 ↔ x.toNat / 2 ^ k % 2 = 0 := by
  have bit : ((x >>> k).signExtend 64 &&& 1#64).toNat = x.toNat / 2 ^ k % 2 := by
    rw [BitVec.toNat_and, toNat_signed, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine (Nat.and_one_is_mod _).trans ?_
    split_ifs <;> omega
  rw [← BitVec.toNat_inj, bit]
  rfl

/-- The test of the highest bit of a 32-bit integer. -/
theorem sign_zero (x : BitVec 32) : (x >>> 31).signExtend 64 = 0#64 ↔ x.toNat < 2 ^ 31 := by
  have := x.isLt
  rw [← BitVec.toNat_inj, toNat_signed, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change _ = 0 ↔ _
  split_ifs <;> omega

/-- The test of a 32-bit integer for zero. -/
theorem signed_zero (h : a < 2 ^ 32) : (BitVec.ofNat 32 a).signExtend 64 = 0#64 ↔ a = 0 := by
  rw [← BitVec.toNat_inj, toNat_signed, toNat_small32 h]
  change _ = 0 ↔ _
  split_ifs <;> omega

/-- A symbolic distance between two literals. -/
theorem far_base (x y : BitVec 64) {a c b : Nat} (h : Nat.beq ((a + c + b) % 2 ^ 64) 0 = true) :
    x + (BitVec.ofNat 64 a + (y + BitVec.ofNat 64 c)) = x - BitVec.ofNat 64 b + y := by
  rw [sub_literal x (c := a + c) (by rwa [Nat.add_comm]), BitVec.ofNat_add, BitVec.add_comm y,
    ← BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]

/-- A symbolic distance after a literal. -/
theorem near_base (x y : BitVec 64) {a b : Nat} (h : Nat.beq ((a + b) % 2 ^ 64) 0 = true) :
    x + (BitVec.ofNat 64 a + y) = x - BitVec.ofNat 64 b + y := by
  rw [sub_literal x (c := a) (by rwa [Nat.add_comm]), BitVec.add_assoc]

/-- Two distances from the same base differ. -/
theorem far_ne (x : BitVec 64) {a b c : Nat} (h : (a + b) % 2 ^ 64 ≠ c % 2 ^ 64) :
    x + (BitVec.ofNat 64 a + BitVec.ofNat 64 b) ≠ x + BitVec.ofNat 64 c := by
  intro eq
  have eq := congrArg (fun y => (y - x).toNat) eq
  simp only [BitVec.add_comm x, BitVec.add_sub_cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat] at eq
  exact h eq

/-- The low half of a sign-extended word. -/
theorem signed_mod (x : BitVec 32) : (x.signExtend 64).toNat % 2 ^ 32 = x.toNat := by
  have := x.isLt
  rw [toNat_signed]
  split_ifs <;> omega

/-- Adding one in 32 bits. -/
theorem word_incr (a : Nat) :
    ((((BitVec.ofNat 64 a).setWidth 32).signExtend 64 + 1#64).setWidth 32).signExtend 64 =
      (BitVec.ofNat 32 (a + 1)).signExtend 64 := by
  congr 1
  rw [BitVec.setWidth_add _ _ (by decide), narrow_signed, narrow_ofNat, BitVec.ofNat_add]
  rfl

/-- The test of a 32-bit sum for zero. -/
theorem word_zero (a : Nat) : (BitVec.ofNat 32 a).signExtend 64 = 0#64 ↔ a % 2 ^ 32 = 0 := by
  rw [← signed_zero (Nat.mod_lt a (by decide : 0 < 2 ^ 32))]
  have : BitVec.ofNat 32 a = BitVec.ofNat 32 (a % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [this]

/-- The number of whole words in a number of bits, shifted with the sign. -/
theorem whole_words (h : a < 2 ^ 63) :
    (BitVec.ofNat 64 a).sshiftRight 5 = BitVec.ofNat 64 (a / 32) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_small h, toInt_small (by omega), Int.shiftRight_eq_div_pow]
  rfl

/-- A right shift of a small number in 32 bits. -/
theorem shift_right32 (h : a < 2 ^ 31) (k : Nat) :
    ((BitVec.ofNat 64 a).setWidth 32 >>> k).signExtend 64 = BitVec.ofNat 64 (a / 2 ^ k) := by
  have le := Nat.div_le_self a (2 ^ k)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, narrow_ofNat,
    toNat_small32 (by omega), ite_eq_left (by omega), toNat_small (by omega)]

/-- A right shift of a small number. -/
theorem shift_right (h : a < 2 ^ 64) (k : Nat) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  have le := Nat.div_le_self a (2 ^ k)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_small h, toNat_small (by omega)]

/-- The lowest bit of a number. -/
theorem odd_zero (h : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 1#64 = 0#64 ↔ a % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, toNat_small h]
  exact iff_of_eq (congrArg (· = 0) (Nat.and_one_is_mod a))

/-- The bits of the bytes above the third. -/
theorem bytes_up (low : 3 < k) (high : k < 256) :
    ((BitVec.ofNat 64 k + 18446744073709551613#64).setWidth 32 <<< 3).signExtend 64 =
      BitVec.ofNat 64 (8 * (k - 3)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split_ifs <;> omega

/-- The bits of the bytes missing to three. -/
theorem bytes_down (low : k ≤ 3) :
    ((3#64 - BitVec.ofNat 64 k).setWidth 32 <<< 3).signExtend 64 =
      BitVec.ofNat 64 (8 * (3 - k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_signed, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split_ifs <;> omega

/-- A shift amount of 64-bit words. -/
theorem shift_amount64 (h : a < 64) : (BitVec.ofNat 64 a &&& 63#64).toNat = a := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 6).trans (by omega)

/-- A left shift of a number. -/
theorem shift_left (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mul_mod _ _ _

/-- A signed 32-bit difference plus one that is not negative. -/
theorem back_steps {a b : Nat} (some : 0 < b) (le : b ≤ a + 1) (small : a < 2 ^ 31) :
    ((((((BitVec.ofNat 64 a).setWidth 32).signExtend 64 - BitVec.ofNat 64 b).setWidth
      32).signExtend 64 + 1#64).setWidth 32).signExtend 64 = BitVec.ofNat 64 (a + 1 - b) := by
  have sum : BitVec.ofNat 64 a - BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (a + 1 - b) := by
    rw [← gap_ge le, BitVec.ofNat_add]
    exact sub_add _ _ _
  rw [narrow_ofNat, signed_small small, BitVec.setWidth_add _ _ (by decide), narrow_signed,
    ← BitVec.setWidth_add _ _ (by decide), sum, narrow_ofNat, signed_small (by omega)]

end BtcLean.Impl.ISA.Symbolic
