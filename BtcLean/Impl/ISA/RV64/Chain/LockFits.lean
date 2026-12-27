import BtcLean.Impl.ISA.RV64.Chain.LockValues

/-!
  # The range of the relative locks

  Checked claims:
  * `step_fits`: every step of the specification keeps the locks far from an
    overflow.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus

variable {h : Nat}

/-- The two locks are far from an overflow. -/
structure LockFits (l : Int × Int) : Prop where
  /-- The height has 32 bits with its sign. -/
  height : -1 ≤ l.1 ∧ l.1 < 2 ^ 31
  /-- The time has 64 bits with its sign. -/
  time : -1 ≤ l.2 ∧ l.2 < 2 ^ 33

/-- A step keeps the locks far from an overflow. -/
theorem step_fits {l : Int × Int} {f : Nat → Nat} {x : TxIn} (fits : LockFits l)
    (high : h + 2 ^ 16 ≤ 2 ^ 31) (times : ∀ k, f k < 2 ^ 32) :
    LockFits (sequenceLockStep f l (x, h)) := by
  obtain ⟨one, two⟩ := fits
  have value := relative_lt x.sequence
  have time := times (h - 1)
  unfold sequenceLockStep
  split_ifs
  · exact ⟨one, two⟩
  · refine ⟨one, ?_⟩
    simp only [relativeLockSeconds, sequenceLockTimeGranularity, Nat.shiftLeft_eq]
    omega
  · refine ⟨?_, two⟩
    simp only
    omega

end BtcLean.Impl.ISA.RV64.Chain
