import BtcLean.Consensus.Pow.Retarget
import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # A period of the difficulty rule in the words of Core

  The difficulty rule measures the time between the first and the last block of
  a period. Core computes it in words of 64 bits on both machines.

  Checked claims:
  * `clamped`: a word with the clamped signed value is the time of the rule.
  * `first_entry`: the ancestor that Core looks up is the first block of the
    period.
  * `walk_stops`: the search for an older target ends at the start of a period
    or at a target below the limit.
  * `late_iff`: the test for a late block on a test network.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (PowParams)

variable {params : PowParams} {last first : BlockHeader} {rest : Branch}

/-- The signed difference of two times. -/
theorem apart_times (x y : UInt32) :
    (x.toBitVec.setWidth 64 - y.toBitVec.setWidth 64).toInt = (x.toNat : Int) - y.toNat := by
  have := x.toNat_lt
  have := y.toNat_lt
  rw [BitVec.toInt_sub, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
    Int.bmod_def]
  split_ifs <;> omega

/-- A word whose signed value is the clamped time. -/
theorem clamped {w : Word} (small : params.targetTimespan < 2 ^ 60)
    (value : w.toInt = min (max ((last.time.toNat : Int) - first.time.toNat)
      (params.targetTimespan / 4 : Nat)) (params.targetTimespan * 4 : Nat)) :
    w = BitVec.ofNat 64 (params.clampedTimespan last.time first.time) := by
  apply BitVec.eq_of_toInt_eq
  have range := PowParams.clampedTimespan_mem params last.time first.time
  rw [value, toInt_small (by omega), PowParams.clampedTimespan]
  split_ifs <;> omega

/-- The ancestor at the start of a period is the entry of the first header. -/
theorem first_entry {w : Word} (lead : 0 < params.interval)
    (period : params.interval ≤ rest.length + 1)
    (start : (last :: rest.headers)[params.interval - 1]? = some first) :
    ∃ a older, Branch.below ((w, last) :: rest) (rest.length + 1 - params.interval) =
      (a, first) :: older := by
  have size : ((w, last) :: rest).length = rest.length + 1 := List.length_cons
  have steps : ((w, last) :: rest).length - 1 - (rest.length + 1 - params.interval) =
      params.interval - 1 := by omega
  rw [Branch.below, steps]
  have head : (((w, last) :: rest).drop (params.interval - 1)).head?.map Prod.snd =
      some first := by
    rw [List.head?_drop, ← List.getElem?_map, List.map_cons]
    exact start
  cases h : ((w, last) :: rest).drop (params.interval - 1) with
  | nil => simp [h] at head
  | cons e older =>
    rw [h] at head
    exact ⟨e.1, older, by rw [← Option.some.inj head]⟩

/-- The walk ends at the start of a period or at another target. -/
theorem walk_stops {height : Nat} {older : List BlockHeader}
    (stop : height % params.interval = 0 ∨ last.bits ≠ params.powLimitCompact) :
    params.minDifficultyWalk height last older = some last.bits := by
  have : ¬(height % params.interval ≠ 0 ∧ last.bits = params.powLimitCompact) := by tauto
  cases older <;> rw [PowParams.minDifficultyWalk, ite_eq_right this]

/-- The comparison of the new time with two spacings after the last block. -/
theorem late_iff {gap : Nat} (small : gap < 2 ^ 60) (x y : UInt32) :
    (BitVec.ofNat 64 gap <<< 1 + x.toBitVec.setWidth 64).toInt < (y.toBitVec.setWidth 64).toInt ↔
      x.toNat + gap * 2 < y.toNat := by
  have := x.toNat_lt
  have := y.toNat_lt
  have wide (z : UInt32) : z.toBitVec.setWidth 64 = BitVec.ofNat 64 z.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, UInt32.toNat_toBitVec, BitVec.toNat_ofNat])
  rw [shift_left, wide, wide, ← BitVec.ofNat_add,
    toInt_small (by omega), toInt_small (by omega)]
  omega

end BtcLean.Impl.ISA.RV64.Chain
