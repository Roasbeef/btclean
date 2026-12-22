import BtcLean.Impl.ISA.Core.StackItemsBuffer
import BtcLean.Impl.ISA.Core.StackItemsPrefix
import BtcLean.Impl.ISA.Core.StackItemsAppend

/-!
  # Core stack ownership with empty vectors

  An empty vector occupies a 24-byte header. Its data pointer is null.
  Only the payload list loses the empty entries. The header array still
  uses the full push count.

  Checked claims:
  * Removing empty payloads leaves the set of live bytes unchanged.
  * Every positive payload has its own allocation, including after a pop.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

variable {items rest : Items} {ptr array reader addr : Word}
  {bytes : List UInt8} {m out : Memory} {live more readable writable : Word → Prop}
  {n k : Nat}

/-- The payloads that have their own allocation, in stack order. -/
def buffers (items : Items) : Items := items.filter fun item => !item.2.isEmpty

/-- Empty vectors use a null pointer. Each nonempty vector has
its own allocation outside caller storage and all later payloads. -/
structure Backed (live readable writable : Word → Prop) (items : Items) : Prop where
  /-- An empty item has no allocation to delete. -/
  null : ∀ a, (a, []) ∈ items → a = 0
  /-- All actual allocations satisfy the usual ownership invariant. -/
  owned : Owned live readable writable (buffers items)

/-- Removing empty items leaves the protected bytes unchanged. -/
theorem withItems_buffers : withItems live (buffers items) = withItems live items := by
  funext x
  apply propext
  constructor
  · rintro (original | ⟨item, member, inside⟩)
    · exact .inl original
    exact .inr ⟨item, (List.mem_filter.mp member).1, inside⟩
  rintro (original | ⟨⟨a, data⟩, member, inside⟩)
  · exact .inl original
  exact .inr ⟨(a, data), List.mem_filter.mpr ⟨member, by
    cases data <;> simp_all⟩, inside⟩

/-- One empty vector needs no payload memory. -/
theorem Backed.zero : Backed live readable writable [(0, [])] :=
  ⟨by simp, .nil⟩

/-- A nonempty payload on the stack has a readable and writable allocation. -/
theorem Backed.fresh (h : Backed live readable writable items)
    (member : (ptr, bytes) ∈ items) (pos : 0 < bytes.length) :
    Heap.Fresh live readable writable 0 0 ptr bytes.length :=
  h.owned.fresh (List.mem_filter.mpr ⟨member, by simpa using List.ne_nil_of_length_pos pos⟩)

/-- Reducing the caller's live set keeps both null and allocated entries. -/
theorem Backed.restrict (h : Backed live readable writable items)
    (sub : ∀ x, more x → live x) : Backed more readable writable items :=
  ⟨h.null, h.owned.restrict sub⟩

/-- Popping the suffix keeps each remaining slot and allocation. -/
theorem Backed.prefix (h : Backed live readable writable (items ++ rest)) :
    Backed live readable writable items := by
  have own := h.owned
  rw [buffers, List.filter_append] at own
  exact ⟨fun a mem => h.null a (List.mem_append_left _ mem), own.prefix⟩

/-- The original ownership invariant covers stacks without empty slots. -/
theorem Owned.backed (h : Owned live readable writable items) :
    Backed live readable writable items := by
  have positive (a : Word) (bs : List UInt8) (mem : (a, bs) ∈ items) : bs ≠ [] := by
    induction items with
    | nil => simp at mem
    | cons first rest ih =>
      obtain ⟨b, ys⟩ := first
      rcases List.mem_cons.mp mem with eq | later
      · cases eq
        exact List.ne_nil_of_length_pos h.head.1
      exact ih h.tail later
  refine ⟨fun a member => (positive a [] member rfl).elim, ?_⟩
  have eq : buffers items = items := by
    apply List.filter_eq_self.mpr
    rintro ⟨a, bs⟩ mem
    simpa using positive a bs mem
  rwa [eq]

/-- Dropping the first slot preserves ownership of every later vector. -/
theorem Backed.tail (h : Backed live readable writable ((ptr, bytes) :: rest)) :
    Backed live readable writable rest := by
  refine ⟨fun a mem => h.null a (List.mem_cons_of_mem _ mem), ?_⟩
  have old := h.owned
  cases bytes with
  | nil => exact old
  | cons b bs => exact old.tail

/-- All payload bytes are live, including the vacuous span of a null vector. -/
theorem Backed.span (h : Backed live readable writable items)
    (member : (ptr, bytes) ∈ items) : Span (withItems live items) ptr bytes.length := by
  cases bytes with
  | nil => exact ⟨by rw [h.null ptr member]; decide, by simp⟩
  | cons b bs =>
    rw [← withItems_buffers]
    exact h.owned.span (List.mem_filter.mpr ⟨member, rfl⟩)

end BtcLean.Impl.ISA.Core.StackItems
