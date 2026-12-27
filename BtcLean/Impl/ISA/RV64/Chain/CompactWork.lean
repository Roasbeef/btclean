import BtcLean.Consensus.Pow.Work
import BtcLean.Impl.ISA.RV64.Chain.CompactValue

/-!
  # The work of a compact target in btcd

  btcd divides `2 ^ 256` by the target plus one, as integers of any size. Core
  and our rule look at the flags of the encoding first. A target that
  overflows is so large that the quotient is zero, so both have the same work.

  Checked claims:
  * `work_none`: an encoding that btcd does not decode to a positive number has
    no work.
  * `work_some`: for all others the quotient is the work.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus.Pow

variable {bits : UInt32}

/-- An encoding that btcd does not decode to a positive number has no work. -/
theorem work_none (none : ¬0 < compactBig bits) : blockProof bits = 0 := by
  by_contra some
  rw [blockProof] at some
  simp only [ite_eq_left_iff, Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true, not_forall,
    exists_prop] at some
  obtain ⟨⟨⟨sign, over⟩, zero⟩, -⟩ := some
  have := compactBig_eq_setCompact sign over
  omega

/-- The work of a positive target is a quotient. -/
theorem work_some (some : 0 < compactBig bits) :
    (blockProof bits : Int) = 2 ^ 256 / (compactBig bits + 1) := by
  have plus : ¬bits.toNat / 2 ^ 23 % 2 = 1 := fun minus => by
    rw [compactBig, ite_eq_left minus] at some
    omega
  have eq : compactBig bits = compactWide bits := by rw [compactBig, ite_eq_right plus]
  have sign : compactNegative bits = false := by
    simp only [compactNegative, plus, decide_false, Bool.and_false]
  cases over : compactOverflow bits
  · have same := compactBig_eq_setCompact sign over
    rw [blockProof_eq_workOfTarget sign over (by omega), workOfTarget, same]
    norm_cast
  · have large := compactOverflow_iff.mp over
    rw [blockProof, over, Bool.or_true, Bool.true_or, ite_eq_left rfl, eq, Nat.cast_zero]
    exact (Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_of_le large)).symm

end BtcLean.Impl.ISA.RV64.Chain
