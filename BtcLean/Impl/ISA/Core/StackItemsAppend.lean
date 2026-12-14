import BtcLean.Impl.ISA.Core.StackItemsOwned

/-!
  # Keeping and extending the contents of a Core stack

  Both insertion paths provide an exact final slot. When the
  array moves, the helper transports the old headers. When the
  array has a spare slot, the prefix stays in place. In either
  case the payload bytes live in separate allocations.

  Checked claims:
  * Preserving a contiguous prefix preserves all its vector headers.
  * Framed client and runtime transitions retain every protected data byte.
  * The updated stack contains the entire prefix followed by the new payload.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

variable {items rest : Items} {ptr array old addr : Word}
  {bytes : List UInt8} {m out : Memory} {live more readable writable : Word → Prop}
  {n k : Nat}

/-- At each occupied index the new array has the same three header
fields as the old one. The two arrays can have the same address. -/
def Headers (m out : Memory) (old array : Word) (count : Nat) : Prop :=
  ∀ i, i < count → ∀ a b c,
    Output.Header m (old + word (24 * i)) a b c →
    Output.Header out (array + word (24 * i)) a b c

/-- Every byte previously owned by a payload survives a transition. -/
def DataKept (m out : Memory) (items : Items) : Prop :=
  ∀ a data, (a, data) ∈ items → ∀ i, i < data.length → out (a + word i) = m (a + word i)

/-- Keeping the previously occupied bytes of the same array preserves
each old header even when a new slot is initialized after it. -/
theorem headersOfReads (same : ∀ i k, i + k ≤ 24 * n →
    readLE out (array + word i) k = readLE m (array + word i) k) :
    Headers m out array array n := by
  intro i hi a b c header
  apply header.after
  intro j fit
  rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
  exact same (24 * i + j) 8 (by omega)

/-- If the runtime preserves the extended live set, it keeps all
the payload contents recorded by the stack. -/
theorem Owned.kept (h : Owned live readable writable items)
    (keep : Keeps (withItems live items) m out) : DataKept m out items := by
  intro a data member i hi
  exact keep _ ((h.span member).2 i hi)

/-- If changes to protected memory stay within caller spans,
they preserve every payload byte. -/
theorem Owned.protectedReads (h : Owned live readable writable items)
    (keep : ∀ a j, Span (withItems live items) a j →
      (∀ b k, Span live b k → DisjointRead b k a j) → readLE out a j = readLE m a j) :
    DataKept m out items := by
  intro a data member i hi
  have fresh := h.fresh member
  have fit : i + 1 ≤ data.length := hi
  have eq := keep _ _ ((h.span member).field i 1 fit)
    (fun _ _ area => (fresh.apart area).flip.field i 1 fit)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The frame of either linked stack insertion protects the old
payloads when its scratch space and the outer vector belong to the caller. -/
theorem Owned.framed {scratch stack : Word} (h : Owned live readable writable items)
    (frame : Span live scratch n) (outer : Span live stack k)
    (keep : ∀ a j, Span (withItems live items) a j → DisjointRead scratch n a j →
      DisjointRead stack k a j → readLE out a j = readLE m a j) :
    DataKept m out items :=
  h.protectedReads fun a j span gap => keep a j span (gap _ _ frame) (gap _ _ outer)

/-- Header transfer and payload framing preserve the represented stack
across both relocation and in-place updates. -/
theorem Contents.after (h : Contents m old items)
    (headers : Headers m out old array items.length) (data : DataKept m out items) :
    Contents out array items := by
  intro i hi
  have original := h i hi
  refine ⟨headers i hi _ _ _ original.1, ?_⟩
  intro j hj
  have member : (items[i].1, items[i].2) ∈ items := List.getElem_mem hi
  exact (data _ _ member j hj).trans (original.2 j hj)

/-- The exact appended vector and preservation of all prior entries
yield the chronological stack in the destination array. -/
theorem Contents.append (h : Contents m old items)
    (headers : Headers m out old array items.length) (data : DataKept m out items)
    (item : Output.Holds out (array + word (24 * items.length)) ptr
      (ptr + word bytes.length) bytes) :
    Contents out array (items ++ [(ptr, bytes)]) := by
  have before := h.after headers data
  intro i hi
  by_cases previous : i < items.length
  · rw [List.getElem_append_left previous]
    exact before i previous
  have eq : i = items.length := by simp at hi; omega
  subst i
  simpa only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] using item

/-- A response protecting the header interval and the remaining
payloads leaves their contents intact. -/
theorem Contents.kept (h : Contents m array items)
    (owned : Owned live readable writable items) (space : Span live array (24 * items.length))
    (keep : Keeps (withItems live items) m out) : Contents out array items :=
  h.after (headersOfReads fun i k fit => keep.read ((prior items space).field i k fit))
    (owned.kept keep)

end BtcLean.Impl.ISA.Core.StackItems
