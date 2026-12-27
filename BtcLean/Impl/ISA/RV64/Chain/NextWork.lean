import BtcLean.Impl.ISA.RV64.Chain.BtcdTestNetDifficulty
import BtcLean.Impl.ISA.RV64.Chain.CompactValue

/-!
  # The next target of a chain that keeps the rules

  btcd computes with integers of any size and the consensus rule with 256 bits.
  Both agree when the old target is valid. btcd also returns the limit at once
  on a network with a fixed difficulty.

  Checked claims:
  * `nextWork_period`: from a valid target btcd gets the bits of
    `calculateNextWorkRequired`.
  * `nextWork_walk`: the search on a test network ends at a block of the chain.
  * `nextWork_fixed`: on a network with a fixed difficulty the rule asks for the
    limit after a chain of blocks with the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus BtcLean.Consensus.Pow

variable {p : PowParams} {h h' : BlockHeader} {l : List BlockHeader} {bits : UInt32}

/-- A valid target is positive and fits in 256 bits. -/
theorem compactBig_valid (limit : p.powLimit < 2 ^ 256) (valid : (p.deriveTarget bits).isSome) :
    0 < compactBig bits ∧ compactBig bits < 2 ^ 256 ∧ compactBig bits = setCompact bits ∧
      setCompact bits ≤ p.powLimit := by
  obtain ⟨t, found⟩ := Option.isSome_iff_exists.mp valid
  obtain ⟨rfl, sign, over, pos, le⟩ := (p.deriveTarget_eq_some_iff bits t).mp found
  have same := compactBig_eq_setCompact sign over
  exact ⟨by omega, by omega, same, le⟩

/-- The product fits in 256 bits, so nothing is lost. -/
theorem nextWork_period (bounds : p.RetargetArithmeticBounded) (free : p.noRetargeting = false)
    (valid : (p.deriveTarget (if p.enforceBip94 then h'.bits else h.bits)).isSome) :
    getCompact
      (if p.powLimit < (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat *
          p.clampedTimespan h.time h'.time / p.targetTimespan then p.powLimit
        else (compactBig (if p.enforceBip94 then h'.bits else h.bits)).toNat *
          p.clampedTimespan h.time h'.time / p.targetTimespan) =
      p.calculateNextWorkRequired h h' := by
  obtain ⟨small, product, limit, -⟩ := bounds
  obtain ⟨-, -, same, le⟩ := compactBig_valid limit valid
  have range := p.clampedTimespan_mem h.time h'.time
  have fits := Nat.mul_le_mul le range.2
  rw [PowParams.calculateNextWorkRequired, free, ite_eq_right Bool.false_ne_true,
    PowParams.retarget, Nat.mod_eq_of_lt (by omega : p.clampedTimespan h.time h'.time < 2 ^ 32),
    Nat.mod_eq_of_lt (lt_of_le_of_lt fits product), same, Int.toNat_natCast]

/-- The first block of a chain has the height zero, so the search stops there. -/
theorem nextWork_walk : p.minDifficultyWalk l.length h l = some (testNetBits p (h :: l)) := by
  suffices (p.minDifficultyWalk l.length h l).isSome by
    obtain ⟨bits, found⟩ := Option.isSome_iff_exists.mp this
    rw [testNetBits, found, Option.getD_some]
  induction l generalizing h with
  | nil =>
    rw [List.length_nil, PowParams.minDifficultyWalk, Nat.zero_mod, ite_eq_right (by tauto)]
    rfl
  | cons h' l ih =>
    rw [PowParams.minDifficultyWalk]
    split
    · exact ih
    · rfl

/-- The search among blocks with the limit finds the limit. -/
theorem testNetBits_fixed (same : ∀ x ∈ l, x.bits = p.powLimitCompact) :
    testNetBits p l = p.powLimitCompact := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    have head := same h (.head _)
    by_cases first : l.length % p.interval = 0
    · rw [testNetBits_stop (.inl first), head]
    · rw [testNetBits_step ⟨first, head⟩]
      exact ih fun x mem => same x (.tail _ mem)

/-- The first block of a period that ends at `h` belongs to the chain. -/
theorem period_first (some : 0 < p.interval) (boundary : (l.length + 1) % p.interval = 0) :
    ∃ h', (h :: l)[p.interval - 1]? = .some h' ∧ h' ∈ h :: l := by
  have ends : p.interval ≤ l.length + 1 :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero boundary)
  have inside : p.interval - 1 < (h :: l).length := by
    rw [List.length_cons]
    omega
  exact ⟨_, List.getElem?_eq_getElem inside, List.getElem_mem inside⟩

/-- A fixed difficulty stays at the limit. -/
theorem nextWork_fixed (some : 0 < p.interval) (fixed : p.noRetargeting = true)
    (same : ∀ x ∈ h :: l, x.bits = p.powLimitCompact) (time : UInt32) :
    p.getNextWorkRequired l.length (h :: l) time = .some p.powLimitCompact := by
  have head := same h (.head _)
  rw [PowParams.getNextWorkRequired]
  split
  · split
    · split
      · rfl
      · rw [nextWork_walk, testNetBits_fixed same]
    · rw [head]
  · rename_i boundary
    obtain ⟨h', found, -⟩ := period_first (h := h) some (not_not.mp boundary)
    rw [found, Option.map_some, PowParams.calculateNextWorkRequired, ite_eq_left fixed, head]

end BtcLean.Impl.ISA.RV64.Chain
