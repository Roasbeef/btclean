import Shrincs.Parallel

/-!
  # Shares for parallel leaf calculations

  A leaf calculation borrows its input from the caller. Splitting a
  discardable fraction repeatedly gives every slot an individual share.

  Checked claims:
  * `splitWorkers` partitions and recovers a resource for a nonempty row.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

private theorem splitHalf (dq : DFrac) : ∃ q : DFrac, q • q = dq := by
  cases dq with
  | discard => exact ⟨.discard, rfl⟩
  | own p =>
    refine ⟨.own p.half, ?_⟩
    change DFrac.own (p.half + p.half) = _
    rw [Qp.half_add_half]
  | ownDiscard p =>
    refine ⟨.ownDiscard p.half, ?_⟩
    change DFrac.ownDiscard (p.half + p.half) = _
    rw [Qp.half_add_half]

/-- For a nonempty row, each callback can borrow a fraction of the input.
Recombining the returned fractions recovers the original resource. -/
theorem splitWorkers {GF : BundledGFunctors} (F : DFrac → IProp GF) [h : DFractional F]
    (m : Nat) (hm : 0 < m) (dq : DFrac) :
    ∃ q : Nat → DFrac, F dq ⊣⊢ iprop([∗list] i ∈ List.range m, F (q i)) := by
  induction m generalizing dq with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨fun _ => dq, (BigSepL.bigSepL_singleton (Φ := fun _ (_ : Nat) => F dq) (x := 0)).symm⟩
    obtain ⟨d, hd⟩ := splitHalf dq
    obtain ⟨q, hq⟩ := ih (by omega) d
    refine ⟨fun i => if i = n then d else q i, ?_⟩
    rw [List.range_succ, ← hd]
    refine (h.dfractional d d).trans (BiEntails.trans ?_ BigSepL.bigSepL_snoc.symm)
    simp only [↓reduceIte]
    have e : iprop([∗list] i ∈ List.range n, F (if i = n then d else q i)) =
        iprop([∗list] i ∈ List.range n, F (q i)) := by
      apply BigSepL.bigSepL_eq
      intro k x hx
      have hl : x < n := List.mem_range.mp (List.mem_of_getElem? hx)
      rw [ite_eq_right hl.ne]
    rw [e]
    constructor
    · iintro ⟨H, H'⟩
      ihave H := hq.1 $$ H
      iframe
    · iintro ⟨H, H'⟩
      ihave H := hq.2 $$ H
      iframe

end Perennial.ShrincsGo
