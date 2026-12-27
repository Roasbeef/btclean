import BtcLean.Impl.ISA.Symbolic.Words
import BtcLean.Impl.ISA.X86.Wide.Machine

/-!
  # Division of one register

  The processor divides a number in two registers. Compilers prepare the high
  one from the low one: they copy its sign for a signed division and clear it
  for an unsigned one. Then the results are the usual ones.

  Checked claims:
  * The signed quotient rounds towards zero. The instruction raises an
    exception for a zero divisor and for the one quotient that does not fit.
  * The unsigned quotient always fits.
  * For small natural numbers the signed results are those of `Nat`, and the
    signed division raises no exception.
-/

namespace BtcLean.Impl.ISA.X86.Wide

variable {n : Nat}

private theorem joined_sign (x : BitVec n) :
    signedJoined (if x.toInt < 0 then BitVec.allOnes n else 0#n) x = x.toInt := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · rw [BitVec.eq_nil x]; decide
  have cast : ((2 ^ n : Nat) : Int) = 2 ^ n := by norm_cast
  have := BitVec.toInt_eq_toNat_cond x
  have := x.isLt
  unfold signedJoined
  split
  · rw [BitVec.toInt_allOnes, ite_eq_left pos]
    split at * <;> omega
  · rw [BitVec.toInt_zero]
    split at * <;> omega

private theorem fits_iff (x d : BitVec n) (pos : 0 < n) :
    Fits n (x.toInt.tdiv d.toInt) ↔ x ≠ BitVec.intMin n ∨ d ≠ -1#n := by
  constructor
  · intro ⟨_, high⟩
    by_contra no
    push Not at no
    obtain ⟨rfl, rfl⟩ := no
    rcases Nat.eq_or_lt_of_le pos with one | more
    · subst one; revert high; decide
    · rw [BitVec.toInt_intMin_of_pos pos, BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes,
        ite_eq_left pos] at high
      simp at high
  · intro h
    rw [← BitVec.toInt_sdiv_of_ne_or_ne x d h]
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩

/-- A signed division by a register. -/
theorem quotients_signed (x d : BitVec n) (pos : 0 < n) :
    quotients true (if x.toInt < 0 then BitVec.allOnes n else 0#n) x d =
      if d ≠ 0#n ∧ (x ≠ BitVec.intMin n ∨ d ≠ -1#n) then some (x.sdiv d, x.srem d) else none := by
  unfold quotients
  dsimp only
  rw [ite_eq_left rfl, joined_sign]
  simp only [fits_iff x d pos, BitVec.ofNat_eq_ofNat]
  refine if_congr Iff.rfl (congrArg some (Prod.ext ?_ ?_)) rfl
  · apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
  · rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]

/-- A signed division of 32 bits. -/
theorem quotients_32 (x d : BitVec 32) :
    quotients true (if x.toInt < 0 then 4294967295#32 else 0#32) x d =
      if d ≠ 0#32 ∧ (x ≠ 2147483648#32 ∨ d ≠ 4294967295#32) then some (x.sdiv d, x.srem d)
      else none := quotients_signed x d (by decide)

/-- A signed division of 64 bits. -/
theorem quotients_64 (x d : BitVec 64) :
    quotients true (if x.toInt < 0 then 18446744073709551615#64 else 0#64) x d =
      if d ≠ 0#64 ∧ (x ≠ 9223372036854775808#64 ∨ d ≠ 18446744073709551615#64) then
        some (x.sdiv d, x.srem d)
      else none := quotients_signed x d (by decide)

/-- An unsigned division by a register. -/
theorem quotients_unsigned (x d : BitVec n) :
    quotients false 0#n x d = if d ≠ 0#n then some (x / d, x % d) else none := by
  have low : joined 0#n x = x.toNat := by
    rw [joined, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
  have fits : x.toNat / d.toNat < 2 ^ n := lt_of_le_of_lt (Nat.div_le_self ..) x.isLt
  unfold quotients
  dsimp only
  rw [ite_eq_right Bool.false_ne_true, low]
  refine if_congr (and_iff_left fits) (congrArg some (Prod.ext ?_ ?_)) rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, BitVec.toNat_udiv]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_umod,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le ..) x.isLt)]

/-- The signed quotient of small numbers. -/
theorem sdiv_small {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (pos : 0 < b) :
    (BitVec.ofNat 32 a).sdiv (BitVec.ofNat 32 b) = BitVec.ofNat 32 (a / b) := by
  rw [← Symbolic.quotient_small ha hb pos, RV64.Wide.quotient, ite_eq_right, ite_eq_left rfl]
  intro eq
  have := congrArg BitVec.toNat eq
  rw [Symbolic.toNat_small32 (by omega)] at this
  exact absurd this pos.ne'

/-- The signed remainder of small numbers. -/
theorem srem_small {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (pos : 0 < b) :
    (BitVec.ofNat 32 a).srem (BitVec.ofNat 32 b) = BitVec.ofNat 32 (a % b) := by
  rw [← Symbolic.remainder_small ha hb, RV64.Wide.remainder, ite_eq_right, ite_eq_left rfl]
  intro eq
  have := congrArg BitVec.toNat eq
  rw [Symbolic.toNat_small32 (by omega)] at this
  exact absurd this pos.ne'

/-- Small numbers are divided without an exception. -/
theorem divisor_small {a b : Nat} (hb : b < 2 ^ 31) (pos : 0 < b) :
    BitVec.ofNat 32 b ≠ 0#32 ∧
      (BitVec.ofNat 32 a ≠ 2147483648#32 ∨ BitVec.ofNat 32 b ≠ 4294967295#32) := by
  have size : (BitVec.ofNat 32 b).toNat = b := Symbolic.toNat_small32 (by omega)
  refine ⟨fun eq => ?_, .inr fun eq => ?_⟩ <;>
  · have := congrArg BitVec.toNat eq
    rw [size, BitVec.toNat_ofNat] at this
    omega

end BtcLean.Impl.ISA.X86.Wide
