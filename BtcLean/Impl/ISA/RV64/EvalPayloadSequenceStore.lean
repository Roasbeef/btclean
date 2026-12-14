import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceSuffix

/-!
  # The owned RV64 stack and the temporary reader buffer

  Checked claims:
  * A protected read keeps the previous stack and payloads intact.
  * An insertion returns ownership of the reader to the next iteration.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The reader is allowed to free its current buffer. All stack
payloads and the entire header allocation must survive. -/
def protect (live : Word → Prop) (items : Items) (array : Word) (count : Nat) : Word → Prop :=
  withRegion (withItems live items) array (24 * count)

/-- Every original live byte is protected during the read. -/
theorem protectSpan (span : Span live a n) :
    Span (protect live items array count) a n :=
  span.mono fun _ h => .inl (.inl h)

/-- The main stack is nonempty and the allocated reader is separate
from all its slots and from every payload on the stack. -/
structure Store (p : Permissions) (live : Word → Prop) (heap : Memory)
    (stack : Word) (items : Items) (array : Word) (count : Nat) (buf : Word) (cap : Nat) :
    Prop where
  /-- There is at least one item. -/
  pos : 0 < items.length
  /-- No occupied item extends beyond the allocated array. -/
  fits : items.length ≤ count
  /-- The caller's vector describes its exact length and capacity. -/
  header : Output.Header heap stack array (array + word (24 * items.length))
    (array + word (24 * count))
  /-- All item payloads are present and independently owned. -/
  contents : Appended p live heap array count items
  /-- The reader owns a separate allocation. -/
  reader : Heap.Fresh (protect live items array count) p.readable p.writable 0 0 buf cap

/-- Protecting the old stack across a read yields the same stack in
the updated heap, with the new reader capacity and backing storage. -/
theorem Store.afterRead (store : Store p live heap (r 10) items array count buf cap)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (keep : Kept (protect live items array count) sp heap out)
    (fresh : Heap.Fresh (protect live items array count) p.readable p.writable 0 0 dest k) :
    Store p live out (r 10) items array count dest k := by
  obtain ⟨contents, owned, slots⟩ := store.contents
  have child := copy.copy.frame
  have frame := copy.reserved.frame
  have stack := copy.copy.stackVec
  refine ⟨store.pos, store.fits, keep.header (protectSpan stack.1) stack.2.2.2.2
    copy.reserved.away.flip store.header,
    ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    fresh⟩
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 store.fits)
    exact keep.external ((StackItems.regionSpan _ slots.2.1.1).field _ _ bound)
      ((slots.apart (StackItems.prior _ child)).flip.field _ _ bound)
      ((slots.apart (StackItems.prior _ frame)).flip.field _ _ bound)
  exact fun _ _ span gap =>
    keep.external (span.mono fun _ hx => .inl hx) (gap _ _ child) (gap _ _ frame)

/-- Once the insertion is complete, the reader is again independent
of the enlarged or reused array and every payload. -/
theorem installed (pos : 0 < items.length) (fits : items.length ≤ count)
    (header : Output.Header heap a array (array + word (24 * items.length))
      (array + word (24 * count)))
    (result : Appended p (withRegion live buf cap) heap array count items)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf cap) :
    Store p live heap a items array count buf cap := by
  obtain ⟨owned, slots, next⟩ := result.2.1.afterInsert result.2.2 reader
  exact ⟨pos, fits, header, ⟨result.1, owned, slots⟩, next⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
