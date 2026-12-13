import BtcLean.Impl.Btcd.RiscV.Heap

/-!
  # Memory permissions for btcd transaction inputs

  Both fork binaries read the same Go fields. A permission on the
  pointer slice alone would say nothing about the pointed-to inputs.

  Checked claims:
  * Every pointer and every sequence field remains accessible after
    the disjoint stack spill at function entry.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV

/-- The pointer slots and the sequence fields reached through them
are readable in slice order. Pointers may repeat. -/
def InputAccess (permit : Word → Nat → Prop) (m : Memory) (cursor : Word) :
    List (BitVec 32) → Prop
  | [] => True
  | _ :: xs => permit cursor 8 ∧ permit (readLE m cursor 8 + 88) 4 ∧
    InputAccess permit m (cursor + 8) xs

/-- The entry spill leaves every readable input pointer intact and
therefore preserves the permissions for its sequence field. -/
theorem InputAccess.after {permit : Word → Nat → Prop} {m : Memory} {spill cursor : Word}
    {xs : List (BitVec 32)} (h : InputAccess permit m cursor xs)
    (cells : InputCells m spill cursor xs) (v : Word) :
    InputAccess permit (store64 m spill v) cursor xs := by
  induction xs generalizing cursor with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨_, slot, _, rest⟩ := cells
    obtain ⟨ptr, field, tail⟩ := h
    exact ⟨ptr, by rw [slot.after v, ← slot.2.2]; exact field, ih tail rest⟩

/-- The Go wrapper, lock time, slice data pointer, slice length,
input pointers and sequence fields are readable at entry. -/
def FinalityAccess (permit : Word → Nat → Prop) {m : Memory} {spill tx : Word}
    {lock : BitVec 32} {xs : List (BitVec 32)} (heap : Heap m spill tx lock xs) : Prop :=
  permit tx 8 ∧ permit (heap.msg + 56) 4 ∧ permit (heap.msg + 8) 8 ∧
    permit (heap.msg + 16) 8 ∧ InputAccess permit m heap.dataPtr xs

end BtcLean.Impl.ISA
