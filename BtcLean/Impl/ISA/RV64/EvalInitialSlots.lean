import BtcLean.Impl.ISA.RV64.EvalInitialRead
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceAdvance
import BtcLean.Impl.ISA.Core.StackItemsBacking

/-!
  # RV64 array growth with null payloads

  Each occupied header moves even if it has no payload. Only the
  nonempty vectors and the reader have independent allocations.

  Checked claims:
  * The linked growth helper retains every earlier slot and payload.
  * The caller may release the reader independently of the grown stack.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents)
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {data buf fresh ptr array a : Word}
  {r : Nat → Word} {m heap out : Memory} {cap count : Nat} {bytes : List UInt8} {items : Items}
open StackCopy (beforeMove bothArrays)
open StackItems (Backed)
variable {old : Word}

/-- The final array and the chronological list of its payloads
satisfy the same memory and ownership conditions after either push. -/
def Entries (p : Permissions) (live : Word → Prop) (m : Memory) (array : Word)
    (count : Nat) (items : Items) : Prop :=
  Contents m array items ∧ Backed live p.readable p.writable items ∧
    Heap.Fresh (withItems live items) p.readable p.writable 0 0 array (24 * count)

/-- Growth relocates the previous headers and preserves their payload
bytes. The new array owns twice the prior number of slots. -/
theorem growEntries
    (result : Full.Result (withItems live items) r old array buf ptr items.length cap bytes m out)
    (contents : Contents m old items) (owned : Backed live p.readable p.writable items)
    (frame : Span live (r 2 + -112) 112) (stack : Span live (r 9) 24)
    (pos : 0 < bytes.length)
    (slots : Heap.Fresh (beforeMove (withItems live items) old items.length)
      p.readable p.writable 0 0 array (48 * items.length))
    (data : Heap.Fresh (bothArrays (withItems live items) old array items.length)
      p.readable p.writable 0 0 ptr bytes.length) :
    Entries p live out array (2 * items.length) (items ++ [(ptr, bytes)]) := by
  have space : Heap.Fresh (withItems live items) p.readable p.writable 0 0
      array (48 * items.length) := freshPrior slots (fun _ h => .inl h)
  have fresh : Heap.Fresh (withRegion (withItems live items) array (48 * items.length))
      p.readable p.writable 0 0 ptr bytes.length :=
    freshPrior data (fun _ h => h.imp_left (fun keep => .inl keep))
  have retained := owned.framed frame stack result.kept
  refine ⟨contents.append result.earlier retained result.top, ?_⟩
  rw [← Nat.mul_assoc]
  exact owned.appendWithArray pos space fresh

/-- The main stack is nonempty and the allocated reader is separate
from all its slots and from every payload on the stack. -/
structure Slots (p : Permissions) (live : Word → Prop) (heap : Memory)
    (stack : Word) (items : Items) (array : Word) (count : Nat) (buf : Word) (cap : Nat) :
    Prop where
  /-- There is at least one item. -/
  pos : 0 < items.length
  /-- No occupied item extends beyond the allocated array. -/
  fits : items.length ≤ count
  /-- The caller's vector describes its exact length and capacity. -/
  header : Output.Header heap stack array (array + word (24 * items.length))
    (array + word (24 * count))
  /-- Nonempty payloads have separate allocations. -/
  contents : Entries p live heap array count items
  /-- The reader owns a separate allocation. -/
  reader : Heap.Fresh (protect live items array count) p.readable p.writable 0 0 buf cap

/-- Once the insertion is complete, the reader is again independent
of the enlarged or reused array and every payload. -/
theorem installedSlots (pos : 0 < items.length) (fits : items.length ≤ count)
    (header : Output.Header heap a array (array + word (24 * items.length))
      (array + word (24 * count)))
    (result : Entries p (withRegion live buf cap) heap array count items)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf cap) :
    Slots p live heap a items array count buf cap := by
  obtain ⟨owned, slots, next⟩ := result.2.1.afterInsert result.2.2 reader
  exact ⟨pos, fits, header, ⟨result.1, owned, slots⟩, next⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
