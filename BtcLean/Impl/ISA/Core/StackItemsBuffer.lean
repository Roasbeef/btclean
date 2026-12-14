import BtcLean.Impl.ISA.Core.StackItemsRelease

/-!
  # Alternating the reader and stack allocations

  Reading a token can replace its buffer while preserving the
  entire stack. Insertion can replace the header array while
  preserving the buffer. Both allocations must remain outside
  every payload, including the new one.

  Checked claims:
  * A live reader allocation can join the stack's protected bytes.
  * After insertion the reader is still fresh against the new stack.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV

variable {live readable writable : Word → Prop} {items : Items} {array reader : Word}
  {n k : Nat}

/-- While inserting a stack item, the complete reader allocation
can join the set protected by every payload and the header array. -/
theorem Owned.withReader (h : Owned live readable writable items)
    (slots : Heap.Fresh (withItems live items) readable writable 0 0 array n)
    (buf : Heap.Fresh (withRegion (withItems live items) array n)
      readable writable 0 0 reader k) :
    Owned (withRegion live reader k) readable writable items ∧
      Heap.Fresh (withItems (withRegion live reader k) items) readable writable 0 0 array n ∧
      Heap.Fresh live readable writable 0 0 reader k := by
  rw [withItems_region]
  exact ⟨h.extended (restrictFresh buf fun _ hx => .inl hx),
    extendFresh slots (buf.apart (regionSpan _ slots.2.1.1)),
    restrictFresh buf fun _ hx => .inl (.inl hx)⟩

/-- After either insertion, the next read can replace the reader
buffer without releasing any part of the new stack. -/
theorem Owned.afterInsert (h : Owned (withRegion live reader k) readable writable items)
    (slots : Heap.Fresh (withItems (withRegion live reader k) items)
      readable writable 0 0 array n)
    (buf : Heap.Fresh live readable writable 0 0 reader k) :
    Owned live readable writable items ∧
      Heap.Fresh (withItems live items) readable writable 0 0 array n ∧
      Heap.Fresh (withRegion (withItems live items) array n)
        readable writable 0 0 reader k := by
  have span := regionSpan live buf.2.1.1
  refine ⟨h.restrict (fun _ hx => .inl hx),
    restrictFresh slots (fun _ => mono (fun _ hx => .inl hx)),
    extendFresh ?_ (slots.apart (prior items span))⟩
  refine ⟨⟨buf.1.1, buf.1.2.1, buf.1.2.2.1, ?_⟩, buf.2⟩
  intro i hi liveAt
  rcases liveAt with hx | ⟨⟨ptr, bytes⟩, member, inside⟩
  · exact buf.1.2.2.2 i hi hx
  exact (Nat.not_lt.mpr ((h.fresh member).apart span i hi)) inside

end BtcLean.Impl.ISA.Core.StackItems
