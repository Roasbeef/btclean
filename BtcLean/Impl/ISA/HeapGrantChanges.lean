import BtcLean.Impl.ISA.HeapGrant
import BtcLean.Impl.ISA.HeapKeeps
import BtcLean.Impl.ISA.Ranges

/-!
  # A request that also fills its block

  Checked claims:
  * Writes to the new block and to ranges that the request may change leave
    its result as the contract allows.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {m mid heap : Memory} {rs qs : List (Word × Nat)}
  {n : Nat} {a : Word}

/-- The writes come after the request. -/
theorem Heap.Grant.changes (g : H.Grant rs m mid n a) (keep : Changes qs mid heap)
    (own : ∀ r ∈ qs, H.Owned mid r.1 r.2) (inside : ∀ r ∈ qs, ∃ z ∈ (a, n) :: rs, Part r z) :
    H.Grant rs m heap n a := by
  obtain ⟨taken, block, room⟩ := Heap.same keep own
  refine ⟨g.fresh, g.aligned, g.nonzero, g.fits, fun x old gap => ?_,
    fun x old => taken ▸ g.taken x old, block ▸ g.live, fun b k live => block ▸ g.blocks b k live,
    fun k more => room ▸ g.room k more⟩
  refine (keep x (outside_iff.mpr fun r mem hit => ?_)).trans (g.kept x old gap)
  obtain ⟨z, mem', part⟩ := inside r mem
  rcases List.mem_cons.mp mem' with rfl | mem'
  · obtain ⟨i, lt, rfl⟩ := (part x hit).offset
    exact g.fresh i lt old
  · exact outside_iff.mp gap z mem' (part x hit)

end BtcLean.Impl.ISA
