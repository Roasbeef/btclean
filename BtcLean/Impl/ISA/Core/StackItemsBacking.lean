import BtcLean.Impl.ISA.Core.StackItemsBacked

/-!
  # Preserving a Core stack across insertion and buffer replacement

  Checked claims:
  * Reading a payload leaves every occupied slot protected.
  * Appending a payload leaves each existing allocation distinct.
  * Writes to the caller frame leave all payload bytes unchanged.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

variable {items rest : Items} {ptr array reader addr : Word}
  {bytes : List UInt8} {m out : Memory} {live more readable writable : Word → Prop}
  {n k : Nat}

/-- A separate reader can be protected during the next stack insertion. -/
theorem Backed.withReader (h : Backed live readable writable items)
    (slots : Heap.Fresh (withItems live items) readable writable 0 0 array n)
    (buf : Heap.Fresh (withRegion (withItems live items) array n)
      readable writable 0 0 reader k) :
    Backed (withRegion live reader k) readable writable items ∧
      Heap.Fresh (withItems (withRegion live reader k) items) readable writable 0 0 array n ∧
      Heap.Fresh live readable writable 0 0 reader k := by
  rw [← withItems_buffers] at slots buf
  obtain ⟨kept, separate, fresh⟩ := h.owned.withReader slots buf
  rw [withItems_buffers] at separate
  exact ⟨⟨h.null, kept⟩, separate, fresh⟩

/-- The reader can be replaced after the stack is published. -/
theorem Backed.afterInsert (h : Backed (withRegion live reader k) readable writable items)
    (slots : Heap.Fresh (withItems (withRegion live reader k) items)
      readable writable 0 0 array n)
    (buf : Heap.Fresh live readable writable 0 0 reader k) :
    Backed live readable writable items ∧
      Heap.Fresh (withItems live items) readable writable 0 0 array n ∧
      Heap.Fresh (withRegion (withItems live items) array n)
        readable writable 0 0 reader k := by
  rw [← withItems_buffers] at slots
  obtain ⟨kept, separate, fresh⟩ := h.owned.afterInsert slots buf
  rw [withItems_buffers] at separate fresh
  exact ⟨⟨h.null, kept⟩, separate, fresh⟩

/-- Appending a fresh nonempty item keeps every preceding null slot. -/
theorem Backed.appendWithArray (h : Backed live readable writable items)
    (pos : 0 < bytes.length)
    (slots : Heap.Fresh (withItems live items) readable writable 0 0 array n)
    (fresh : Heap.Fresh (withRegion (withItems live items) array n)
      readable writable 0 0 ptr bytes.length) :
    Backed live readable writable (items ++ [(ptr, bytes)]) ∧
    Heap.Fresh (withItems live (items ++ [(ptr, bytes)])) readable writable 0 0 array n := by
  rw [← withItems_buffers] at slots fresh
  obtain ⟨kept, separate⟩ := h.owned.appendWithArray pos slots fresh
  have eq : buffers (items ++ [(ptr, bytes)]) = buffers items ++ [(ptr, bytes)] := by
    simp [buffers, List.ne_nil_of_length_pos pos]
  rw [← eq, withItems_buffers] at separate
  refine ⟨⟨?_, eq.symm ▸ kept⟩, separate⟩
  intro a mem
  rcases List.mem_append.mp mem with old | added
  · exact h.null a old
  simp [Ne.symm (List.ne_nil_of_length_pos pos)] at added

/-- Keeping the protected bytes preserves each nonempty payload. -/
theorem Backed.protectedReads (h : Backed live readable writable items)
    (keep : ∀ a j, Span (withItems live items) a j →
      (∀ b k, Span live b k → DisjointRead b k a j) → readLE out a j = readLE m a j) :
    DataKept m out items := by
  rw [← withItems_buffers] at keep
  intro a data member i hi
  have ne := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hi)
  exact h.owned.protectedReads keep a data
    (List.mem_filter.mpr ⟨member, by simpa using ne⟩) i hi

/-- Changes confined to the two caller spans preserve every payload. -/
theorem Backed.framed {scratch stack : Word} (h : Backed live readable writable items)
    (frame : Span live scratch n) (outer : Span live stack k)
    (keep : ∀ a j, Span (withItems live items) a j → DisjointRead scratch n a j →
      DisjointRead stack k a j → readLE out a j = readLE m a j) :
    DataKept m out items :=
  h.protectedReads fun a j span gap => keep a j span (gap _ _ frame) (gap _ _ outer)

end BtcLean.Impl.ISA.Core.StackItems
