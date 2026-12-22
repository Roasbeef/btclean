import BtcLean.Impl.ISA.X86.EvalInitialRead
import BtcLean.Impl.ISA.X86.EvalPayloadSequencePlace

/-!
  # The null signature survives x86-64 vector growth

  For the stack length and capacity, an empty item occupies its entire
  24-byte header. Only a nonempty payload needs backing storage.

  Checked claims:
  * The reader is separate from the header array and all actual payloads.
  * A full insertion copies each header and preserves all payloads.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}

open StackCopy (beforeMove bothArrays)

/-- Every occupied slot stores a vector, every nonempty vector has
its own allocation, and the array has room for the stated capacity. -/
def Entries (p : Permissions) (live : Word → Prop) (heap : Memory) (array : Word)
    (count : Nat) (items : Items) : Prop :=
  Contents heap array items ∧ Backed live (GetOp.UserPermit p.readable)
    (GetOp.UserPermit p.writable) items ∧
    DataAllocation (withItems live items) p array (24 * count)

/-- Relocating the full array doubles its capacity, preserves each
vector including the null signature and appends the key payload. -/
theorem growEntries
    (result : FullStack (withItems live items) sp low stack old array buf ptr items.length cap
      m out bytes)
    (contents : Contents m old items)
    (owned : Backed live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items)
    (frame : Span live (low + 16) 120) (object : Span live stack 24) (pos : 0 < bytes.length)
    (slots : DataAllocation (beforeMove (withItems live items) old items.length)
      p array (48 * items.length))
    (payload : DataAllocation (bothArrays (withItems live items) old array items.length)
      p ptr bytes.length) :
    Entries p live out array (2 * items.length) (items ++ [(ptr, bytes)]) := by
  have space : DataAllocation (withItems live items) p array (48 * items.length) :=
    StackItems.restrictFresh slots (fun _ h => .inl h)
  have fresh : DataAllocation (withRegion (withItems live items) array (48 * items.length))
      p ptr bytes.length :=
    StackItems.restrictFresh payload (fun _ h => h.imp_left (fun keep => .inl keep))
  have prior := owned.framed frame object result.effects
  refine ⟨contents.append result.earlier prior result.item, ?_⟩
  rw [← Nat.mul_assoc]
  exact owned.appendWithArray pos space fresh

/-- The chronological stack occupies the first slots of an allocated
array. The temporary reader allocation is separate from all of it. -/
structure Slots (p : Permissions) (live : Word → Prop) (heap : Memory)
    (stack : Word) (items : Items) (array : Word) (count : Nat) (buf : Word) (cap : Nat) :
    Prop where
  /-- At least one slot is occupied. -/
  pos : 0 < items.length
  /-- The occupied prefix fits the array. -/
  fits : items.length ≤ count
  /-- The vector endpoints give both length and capacity. -/
  header : Output.Header heap stack array (array + word (24 * items.length))
    (array + word (24 * count))
  /-- All payloads and headers are accounted for. -/
  contents : Entries p live heap array count items
  /-- The temporary key vector lies outside the stack storage. -/
  reader : DataAllocation (occupied live array count items) p buf cap

/-- After publication the reader again lies outside the stack and
every payload, including the just allocated key. -/
theorem installedSlots (pos : 0 < items.length) (fits : items.length ≤ count)
    (header : Output.Header heap a array (array + word (24 * items.length))
      (array + word (24 * count)))
    (result : Entries p (withBuffer live buf cap) heap array count items)
    (reader : DataAllocation live p buf cap) :
    Slots p live heap a items array count buf cap := by
  obtain ⟨owned, slots, next⟩ := result.2.1.afterInsert result.2.2 reader
  exact ⟨pos, fits, header, ⟨result.1, owned, slots⟩, next⟩

/-- A null signature has no backing bytes to add to the live set. -/
theorem withZero (live : Word → Prop) : withItems live [(0, [])] = live := by
  funext x
  simp [withItems]

/-- The live key reader and one occupied null slot satisfy the same
array invariant used after a payload has been appended. -/
theorem KeyRead.slots
    (h : KeyRead p live r m base low sp fs err ret stop array cursor buf token t) :
    Slots p live t.mem (r 7) [(0, [])] array 1 buf token.data.length := by
  refine ⟨by decide, by decide, h.head, ⟨?_, .zero, ?_⟩, ?_⟩
  · intro i ok
    obtain rfl : i = 0 := by simpa using ok
    simpa [word] using (show Output.Holds t.mem array 0 0 [] from
      ⟨h.empty, by simp⟩)
  · rw [withZero]
    exact h.alloc
  · rw [occupied, withZero]
    exact h.fresh

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
