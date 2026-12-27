import BtcLean.Impl.ISA.RV64.Parse.OpenVector

/-!
  # Vectors that survive the steps of a reader on RV64

  Checked claims:
  * `OpenVector.before`: the block of a vector was not in use in an earlier
    memory either.
  * `OpenVector.since`: a vector survives a step that leaves its header and its
    block alone.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {α : Type} {H : Heap (Data p)} {L : RowLayout α}
  {m mid heap out : Memory} {h d : Word} {xs : List α} {S : List (Word × Nat)} {c : Nat}

/-- The block was not in use earlier. -/
theorem OpenVector.before (s : OpenVector H L mid h d xs heap) (step : Since H [] S c m mid) :
    OpenVector H L m h d xs heap := by
  have ⟨first, last, stop, block, rows⟩ := s
  exact ⟨first, last, stop, { block with fresh := block.fresh.since step },
    rows.away fun y => Or.imp_left fun own => step.used y own (by simp [Outside])⟩

/-- The vector survives a step. -/
theorem OpenVector.since (s : OpenVector H L m h d xs heap) (step : Since H [] S c heap out)
    (header : Copy heap out h h 24) (own : ∀ q ∈ S, ∀ y, Hits q y → H.taken m y) :
    OpenVector H L m h d xs out := by
  have ⟨first, last, stop, block, rows⟩ := s
  refine ⟨by rv_fact, by rv_fact, by rv_fact, block.since step,
    rows.since step (by simpa using fun a n mem y hit => .inl (own (a, n) mem y hit))
      (step.copy block.taken fun q mem y hit other => block.fresh y other (own q mem y hit))⟩

end BtcLean.Impl.ISA.RV64.Parse
