import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.Ranges

/-!
  # Changes of the memory after others

  The loop can take a new object from the heap and write it later. For the caller this is no
  change, because the object was free before.

  Checked claims:
  * Changes in ranges that were free before, or that the first changes already have, add no
    range.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- Changes after others, in ranges that were free before or that the others already have. -/
theorem GoSpent.past {H : GoHeap} {sp : Word} {qs rs : List (Word × Nat)} {one two : Nat}
    {m heap out : Memory} (first : GoSpent H sp qs one m heap)
    (second : GoSpent H sp rs two heap out)
    (sub : ∀ r ∈ rs, ∀ x, Hits r x → ¬H.live m x ∨ ∃ q ∈ qs, Hits q x) :
    GoSpent H sp qs (one + two) m out := by
  refine ⟨first.grown.trans second.grown, fun x safe away => ?_⟩
  refine (second.kept x (safe.grown first.grown) fun r mem => ?_).trans (first.kept x safe away)
  by_contra! inside
  rcases sub r mem x inside with free | ⟨q, one, hit⟩
  · exact free safe.live
  · exact Nat.not_lt.mpr (away q one) hit

end BtcLean.Impl.ISA
