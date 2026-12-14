import BtcLean.Impl.ISA.X86.EvalPayloadSequenceFrame

/-!
  # The x86-64 stack and reusable reader at a push boundary

  During the reader call all stack storage is live. During insertion
  the reader becomes live and the old array may be released.

  Checked claims:
  * A write confined to caller-owned fields preserves all represented items.
  * Both insertion paths provide the storage needed for the next read.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

/-- The complete array and each payload remain live during a reader call. -/
abbrev occupied (live : Word → Prop) (array : Word) (count : Nat) (items : Items) :=
  withRegion (withItems live items) array (24 * count)

/-- Terminal cleanup retains the stack and caller outside the retired helper frame. -/
def protect (live : Word → Prop) (low array : Word) (count : Nat) (items : Items)
    (x : Word) : Prop :=
  occupied live array count items x ∧ 112 ≤ (x - (low + 16)).toNat

/-- The temporary buffer and previous payloads stay live during insertion. -/
abbrev inserting (live : Word → Prop) (buf : Word) (cap : Nat) (items : Items) :=
  withItems (withBuffer live buf cap) items

/-- The reader has its own allocation. The stack owns every occupied
vector and all slots up to the capacity, including unused slots. -/
structure Stack (p : Permissions) (live : Word → Prop) (m : Memory)
    (array : Word) (count : Nat) (items : Items) (buf : Word) (cap : Nat) : Prop where
  /-- The occupied prefix is nonempty. -/
  depth : 0 < items.length
  /-- All occupied slots fit. -/
  fits : items.length ≤ count
  /-- The represented items own their allocation. -/
  stored : Appended p live m array count items
  /-- The reader allocation is separate from all stack storage. -/
  reader : DataAllocation (occupied live array count items) p buf cap

/-- Changes inside caller spans cannot touch the allocated header array
or any of the stack's payloads. The reader may be replaced independently. -/
theorem Stack.after {dest : Word} (stack : Stack p live m array count items buf cap)
    (reader : DataAllocation (occupied live array count items) p dest k)
    (keep : ∀ a j, Span (occupied live array count items) a j →
      (∀ b n, Span live b n → DisjointRead b n a j) → readLE out a j = readLE m a j) :
    Stack p live out array count items dest k := by
  obtain ⟨pos, fits, ⟨contents, owned, slots⟩, _⟩ := stack
  refine ⟨pos, fits, ⟨contents.after (StackItems.headersOfReads ?_) ?_, owned, slots⟩, reader⟩
  · intro i j bound
    have room := bound.trans (Nat.mul_le_mul_left 24 fits)
    exact keep _ _ ((StackItems.regionSpan _ slots.2.1.1).field i j room)
      fun _ _ span => (slots.apart (StackItems.prior items span)).flip.field i j room
  exact owned.protectedReads fun _ _ span => keep _ _ (span.mono fun _ h => .inl h)

/-- A successful insertion leaves the new stack separate from the
entire current reader capacity. -/
theorem Stack.inserted (stored : Appended p (withBuffer live buf cap) m array count items)
    (reader : DataAllocation live p buf cap)
    (pos : 0 < items.length) (fits : items.length ≤ count) :
    Stack p live m array count items buf cap := by
  obtain ⟨contents, owned, slots⟩ := stored
  obtain ⟨prior, block, free⟩ := StackItems.Owned.afterInsert owned slots reader
  exact ⟨pos, fits, ⟨contents, prior, block⟩, free⟩

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
