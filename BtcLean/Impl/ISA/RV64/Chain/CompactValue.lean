import BtcLean.Consensus.Pow.CheckProofOfWork

/-!
  # The compact target encoding in btcd

  btcd decodes a target into an integer of any size and sign. Core and our rule
  decode it into 256 bits and two flags. Both agree on the targets that pass
  the range check.

  Checked claims:
  * `compactBig_eq_setCompact`: for a target that is not negative and does not
    overflow, both values are the same.
  * `compactBig_range`: btcd's two comparisons, with zero and with the limit, are
    the range check of the rule.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus BtcLean.Consensus.Pow

/-- The decoded number without its sign. No bit is lost. -/
def compactWide (bits : UInt32) : Nat :=
  if compactSize bits ≤ 3 then compactWord bits
  else compactWord bits * 256 ^ (compactSize bits - 3)

/-- The integer that CompactToBig returns. -/
def compactBig (bits : UInt32) : Int :=
  if bits.toNat / 2 ^ 23 % 2 = 1 then -(compactWide bits : Int) else compactWide bits

variable {bits : UInt32}

/-- The mantissa has 23 bits. -/
theorem word_lt (bits : UInt32) : compactWord bits < 2 ^ 23 := by
  unfold compactWord
  split
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by norm_num))
  · exact Nat.mod_lt _ (by norm_num)

private theorem wide_zero : compactWide bits = 0 ↔ compactWord bits = 0 := by
  unfold compactWide
  split
  · rfl
  · simp

private theorem setCompact_eq (bits : UInt32) :
    setCompact bits = compactWide bits % 2 ^ 256 := by
  unfold setCompact compactWide
  split
  · exact (Nat.mod_eq_of_lt (lt_trans (word_lt bits) (by norm_num))).symm
  · rfl

/-- A number of `a` bytes that is shifted by `b` bytes. -/
private theorem shifted {w a b c : Nat} (small : w < 256 ^ a) (le : a + b ≤ c) :
    w * 256 ^ b < 256 ^ c :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (by positivity))
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) le)

private theorem shifted_ge {w a b c : Nat} (large : 256 ^ a ≤ w) (le : c ≤ a + b) :
    256 ^ c ≤ w * 256 ^ b :=
  le_trans (Nat.pow_le_pow_right (by norm_num) le)
    (by rw [pow_add]; exact Nat.mul_le_mul_right _ large)

/-- The flag of an overflow is set exactly for the values above 256 bits. -/
theorem compactOverflow_iff : compactOverflow bits = true ↔ 2 ^ 256 ≤ compactWide bits := by
  have small := word_lt bits
  rw [show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num]
  simp only [compactOverflow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq,
    decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨some, over⟩
    have big : ¬compactSize bits ≤ 3 := by omega
    rw [compactWide, ite_eq_right big]
    rcases over with (over | ⟨large, over⟩) | ⟨large, over⟩
    · exact shifted_ge (a := 0) (by omega) (by omega)
    · exact shifted_ge (a := 1) (by omega) (by omega)
    · exact shifted_ge (a := 2) (by omega) (by omega)
  · intro large
    by_contra none
    rw [not_and_or] at none
    refine absurd large (not_le.mpr ?_)
    rcases none with zero | none
    · rw [wide_zero.mpr (by tauto)]
      positivity
    unfold compactWide
    split
    · exact lt_trans small (by norm_num)
    · simp only [not_or, not_and_or, not_lt] at none
      by_cases one : compactWord bits ≤ 0xff
      · exact shifted (a := 1) (by omega) (by omega)
      by_cases two : compactWord bits ≤ 0xffff
      · exact shifted (a := 2) (by omega) (by omega)
      exact shifted (a := 3) (by omega) (by omega)

/-- Both values are the same for a target without flags. -/
theorem compactBig_eq_setCompact (sign : compactNegative bits = false)
    (over : compactOverflow bits = false) : compactBig bits = setCompact bits := by
  have small : compactWide bits < 2 ^ 256 := by
    by_contra large
    rw [compactOverflow_iff.mpr (not_lt.mp large)] at over
    contradiction
  rw [setCompact_eq, Nat.mod_eq_of_lt small, compactBig]
  split
  · have zero : compactWord bits = 0 := by
      by_contra some
      simp_all [compactNegative]
    rw [wide_zero.mpr zero]
    rfl
  · rfl

/-- btcd accepts a target if it is positive and not above the limit. This is
the range check of the rule, and both have the same target. -/
theorem compactBig_range (p : PowParams) (limit : p.powLimit < 2 ^ 256) :
    0 < compactBig bits ∧ compactBig bits ≤ p.powLimit ↔
      ∃ t : Nat, p.deriveTarget bits = some t ∧ compactBig bits = t := by
  constructor
  · rintro ⟨pos, le⟩
    have plus : ¬bits.toNat / 2 ^ 23 % 2 = 1 := fun minus => by
      rw [compactBig, ite_eq_left minus] at pos
      omega
    have eq : compactBig bits = compactWide bits := by rw [compactBig, ite_eq_right plus]
    have sign : compactNegative bits = false := by
      simp only [compactNegative, plus, decide_false, Bool.and_false]
    have over : compactOverflow bits = false := by
      by_contra over
      have := compactOverflow_iff.mp (by simpa using over)
      omega
    have same := compactBig_eq_setCompact sign over
    exact ⟨_, (p.deriveTarget_eq_some_iff bits _).mpr ⟨rfl, sign, over, by omega, by omega⟩, same⟩
  · rintro ⟨t, found, eq⟩
    obtain ⟨_, _, _, pos, le⟩ := (p.deriveTarget_eq_some_iff bits t).mp found
    omega

end BtcLean.Impl.ISA.RV64.Chain
