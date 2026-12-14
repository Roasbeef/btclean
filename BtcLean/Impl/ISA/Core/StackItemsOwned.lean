import BtcLean.Impl.ISA.Core.StackItems

/-!
  # Changing the protected storage of a Core stack

  The vector allocation is separate from the payload allocations.
  It can move without changing which bytes each payload owns.
  A new payload and a new header allocation are both fresh with
  respect to the live payloads.

  Checked claims:
  * Restricting the caller live set preserves ownership.
  * A disjoint array can join the live set for every payload.
  * A fresh nonempty buffer can be appended at the top.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

variable {items rest : Items} {ptr array old addr : Word}
  {bytes : List UInt8} {m out : Memory} {live more readable writable : Word → Prop}
  {n k : Nat}

/-- Add one allocation to the caller's live bytes. -/
def withRegion (live : Word → Prop) (addr : Word) (n : Nat) (x : Word) : Prop :=
  live x ∨ (x - addr).toNat < n

/-- Protecting an array and the payloads gives the same live set
in either order. -/
theorem withItems_region :
    withItems (withRegion live addr n) items = withRegion (withItems live items) addr n := by
  funext x
  apply propext
  simp only [withItems, withRegion, or_assoc, or_left_comm, or_comm]

/-- The full extent of a new region is protected by the extended live set. -/
theorem regionSpan (live : Word → Prop) (fit : addr.toNat + n ≤ 2 ^ 64) :
    Span (withRegion live addr n) addr n := by
  refine ⟨fit, ?_⟩
  intro i hi
  right
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- Removing an item cannot enlarge the live set. -/
theorem dropHead {x : Word} (h : withItems live rest x) :
    withItems live ((ptr, bytes) :: rest) x := by
  rcases h with original | ⟨item, member, atByte⟩
  · exact .inl original
  exact .inr ⟨item, List.mem_cons_of_mem _ member, atByte⟩

/-- Protecting one additional disjoint region preserves freshness. -/
theorem extendFresh (h : Heap.Fresh live readable writable 0 0 ptr k)
    (gap : DisjointRead addr n ptr k) :
    Heap.Fresh (withRegion live addr n) readable writable 0 0 ptr k := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, ?_⟩, h.2⟩
  intro i hi after
  exact after.elim (h.1.2.2.2 i hi) (Nat.not_lt.mpr (gap i hi))

/-- All payloads remain owned if the caller needs fewer protected bytes. -/
theorem Owned.restrict (h : Owned live readable writable items)
    (sub : ∀ x, more x → live x) : Owned more readable writable items := by
  induction items with
  | nil => exact .nil
  | cons item rest ih =>
    obtain ⟨a, data⟩ := item
    exact ⟨h.head.1, restrictFresh h.head.2 (fun _ => mono sub), ih h.tail⟩

/-- Extending the caller's protection by a fresh array preserves
each existing allocation, including during deletion in push order. -/
theorem Owned.extended (h : Owned live readable writable items)
    (fresh : Heap.Fresh (withItems live items) readable writable 0 0 addr n) :
    Owned (withRegion live addr n) readable writable items := by
  induction items with
  | nil => exact .nil
  | cons item rest ih =>
    obtain ⟨a, data⟩ := item
    have own := h.span (ptr := a) (bytes := data) List.mem_cons_self
    have gap := fresh.apart own
    refine ⟨h.head.1, restrictFresh (extendFresh h.head.2 gap) ?_,
      ih h.tail (restrictFresh fresh fun _ => dropHead)⟩
    intro x hx
    rcases hx with (start | added) | old
    · exact .inl (.inl start)
    · exact .inr added
    exact .inl (.inr old)

/-- Appending a new nonempty allocation keeps every earlier payload
separate from the new item and from every later item. -/
theorem Owned.append (h : Owned live readable writable items) (pos : 0 < bytes.length)
    (fresh : Heap.Fresh (withItems live items) readable writable 0 0 ptr bytes.length) :
    Owned live readable writable (items ++ [(ptr, bytes)]) := by
  induction items with
  | nil => exact ⟨pos, fresh, .nil⟩
  | cons item rest ih =>
    obtain ⟨a, data⟩ := item
    have own := h.span (ptr := a) (bytes := data) List.mem_cons_self
    have gap := fresh.apart own
    refine ⟨h.head.1, restrictFresh (extendFresh h.head.2 gap) ?_,
      ih h.tail (restrictFresh fresh fun _ => dropHead)⟩
    intro x hx
    rcases hx with start | ⟨added, member, atByte⟩
    · exact .inl (.inl start)
    rcases List.mem_append.mp member with old | last
    · exact .inl (.inr ⟨added, old, atByte⟩)
    obtain rfl := List.mem_singleton.mp last
    exact .inr atByte

end BtcLean.Impl.ISA.Core.StackItems
