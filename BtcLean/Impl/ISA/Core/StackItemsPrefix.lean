import BtcLean.Impl.ISA.Core.StackItems

/-!
  # Ownership of a stack prefix after popping operands

  The chronological list keeps the top item at the end. Removing
  a suffix never changes the addresses of earlier payloads.

  Checked claims:
  * Every prefix inherits the stored vectors and their exact contents.
  * Earlier allocations remain fresh with the smaller set of live bytes.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV

variable {items rest : Items} {live readable writable : Word → Prop}
  {array : Word} {m : Memory}

/-- A live caller byte or retained payload in the prefix belonged
to the original stack before the suffix was removed. -/
theorem priorAppend {x : Word} (rest : Items) (h : withItems live items x) :
    withItems live (items ++ rest) x := by
  rcases h with h | ⟨item, mem, pos⟩
  · exact .inl h
  exact .inr ⟨item, List.mem_append_left _ mem, pos⟩

/-- Dropping the final operands preserves ownership of all earlier
payloads, including their original separation from the caller. -/
theorem Owned.prefix (h : Owned live readable writable (items ++ rest)) :
    Owned live readable writable items := by
  induction items with
  | nil => exact Owned.nil
  | cons item items ih =>
    obtain ⟨ptr, bytes⟩ := item
    have old : Owned live readable writable ((ptr, bytes) :: (items ++ rest)) := h
    exact ⟨old.head.1, restrictFresh old.head.2 (fun _ hx => priorAppend rest hx),
      ih old.tail⟩

/-- The initial slots refer to exactly the same byte arrays
after a suffix is no longer counted in the stack depth. -/
theorem Contents.prefix (h : Contents m array (items ++ rest)) :
    Contents m array items := by
  intro i hi
  have entry := h i (by simp only [List.length_append]; omega)
  simpa only [List.getElem_append_left hi] using entry

end BtcLean.Impl.ISA.Core.StackItems
