import BtcLean.Block.BlockHash
import BtcLean.Impl.ISA.RV64.Chain.CompactValue

/-!
  # The decision of btcd's checkProofOfWork

  The function first checks the range of the target and then compares the hash
  with it. A flag can turn off the second check.

  Checked claims:
  * `powVerdict_eq_none_iff`: no error means that the header meets the
    proof-of-work rule of the consensus model.
  * `powVerdict_range`: without the second check, it means that the rule can
    derive a target.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus BtcLean.Consensus.Pow

/-- The code of the error, if there is one. Code 8 is ErrUnexpectedDifficulty,
and code 9 is ErrHighHash. -/
def powVerdict (limit : Int) (h : BlockHeader) (check : Bool) : Option Nat :=
  if compactBig h.bits ≤ 0 ∨ limit < compactBig h.bits then some 8
  else if check ∧ compactBig h.bits < hashToNat h.hash then some 9
  else none

variable {p : PowParams} {h : BlockHeader}

/-- Without the check of the hash, no error means that the target is in
range. -/
theorem powVerdict_range (limit : p.powLimit < 2 ^ 256) :
    powVerdict p.powLimit h false = none ↔ ∃ t, p.deriveTarget h.bits = some t := by
  have range := compactBig_range (bits := h.bits) p limit
  unfold powVerdict
  split_ifs with bad high
  · refine iff_of_false (by simp) fun ⟨t, eq⟩ => ?_
    have : 0 < compactBig h.bits ∧ compactBig h.bits ≤ p.powLimit := by
      refine range.mpr ⟨t, eq, ?_⟩
      have := (p.deriveTarget_eq_some_iff h.bits t).mp eq
      rw [compactBig_eq_setCompact this.2.1 this.2.2.1, this.1]
    omega
  · exact absurd high.1 (by decide)
  · obtain ⟨t, eq, _⟩ := range.mp ⟨by omega, by omega⟩
    exact iff_of_true rfl ⟨t, eq⟩

/-- No error means that the header meets the proof-of-work rule. -/
theorem powVerdict_eq_none_iff (limit : p.powLimit < 2 ^ 256) :
    powVerdict p.powLimit h true = none ↔ p.checkProofOfWork h.hash h.bits = true := by
  have range := compactBig_range (bits := h.bits) p limit
  rw [p.checkProofOfWork_iff]
  unfold powVerdict
  split_ifs with bad high
  · refine iff_of_false (by simp) fun ⟨t, eq, _⟩ => ?_
    have : 0 < compactBig h.bits ∧ compactBig h.bits ≤ p.powLimit := by
      refine range.mpr ⟨t, eq, ?_⟩
      have := (p.deriveTarget_eq_some_iff h.bits t).mp eq
      rw [compactBig_eq_setCompact this.2.1 this.2.2.1, this.1]
    omega
  · obtain ⟨t, eq, same⟩ := range.mp ⟨by omega, by omega⟩
    refine iff_of_false (by simp) fun ⟨u, eq', le⟩ => ?_
    rw [eq] at eq'
    cases eq'
    have := high.2
    omega
  · obtain ⟨t, eq, same⟩ := range.mp ⟨by omega, by omega⟩
    refine iff_of_true rfl ⟨t, eq, ?_⟩
    simp only [true_and, not_lt] at high
    omega

end BtcLean.Impl.ISA.RV64.Chain
