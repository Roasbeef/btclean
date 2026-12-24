import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.Slices

/-!
  # Stores to a caller's variable

  A routine may write a result to memory that belongs to its caller. The
  same store applied to the starting memory gives a new starting point for
  the routine, and nothing else changes.

  Checked claims:
  * The storage of the routine stays intact relative to the new start.
  * The store does not change which bytes are in use.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {base m : Memory}
  {mine : List (Word × Nat)} {k n : Nat} {a v : Word}

/-- A store changes its own range. -/
theorem storeLE_changes : Changes [(a, n)] m (storeLE n m a v) := by
  intro x out
  have far := outside_iff.mp out (a, n) List.mem_cons_self
  simp only [storeLE]
  exact ite_eq_right far

/-- A store to bytes in use changes nothing about the storage. -/
theorem Heap.same_store (own : H.Owned m a n) : H.taken (storeLE n m a v) = H.taken m ∧
    H.block (storeLE n m a v) = H.block m ∧ H.room (storeLE n m a v) = H.room m :=
  Heap.same storeLE_changes (by simpa using own)

/-- Both memories receive the same store. -/
theorem HeapWork.poke (h : HeapWork H S base m mine k) (own : H.Owned base a n) :
    HeapWork H S (storeLE n base a v) (storeLE n m a v) mine k := by
  have own2 : H.Owned m a n := fun i lt => h.old (own i lt)
  obtain ⟨taken, block, room⟩ := Heap.same_store (v := v) own2
  obtain ⟨taken0, block0, -⟩ := Heap.same_store (v := v) own
  refine ⟨fun i lt => taken ▸ h.stack i lt, fun x mem out => ?_, fun b mem => block ▸ h.live b mem,
    fun b mem x hit => taken0 ▸ h.fresh b mem x hit, h.away, h.apart, h.usable, room ▸ h.room,
    fun b j pos old => block ▸ h.older b j pos (block0 ▸ old)⟩
  rw [taken0] at mem
  have old := h.keeps x mem out
  refine ⟨?_, taken ▸ old.2⟩
  simp only [storeLE]
  split
  · rfl
  · exact old.1

/-- Seen from the old start, the routine changed its stack and the variable. -/
theorem HeapWork.unpoke (h : HeapWork H S (storeLE n base a v) m mine k)
    (own : H.Owned base a n) : H.Keeps [S, (a, n)] base m := by
  obtain ⟨taken, -, -⟩ := Heap.same_store (v := v) own
  intro x mem out
  simp only [outside_iff, List.forall_mem_cons] at out
  have old := h.keeps x (taken ▸ mem) (outside_iff.mpr (by simpa using out.1))
  exact ⟨old.1.trans (storeLE_changes x (outside_iff.mpr (by simpa using out.2.1))), old.2⟩

end BtcLean.Impl.ISA
