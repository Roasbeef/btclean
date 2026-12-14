import BtcLean.Impl.ISA.X86.EvalPayloadFull
import BtcLean.Impl.ISA.Core.StackItemsRelease

/-!
  # The x86-64 interpreter appends one represented item

  Every live payload retains its pointer and bytes. Relocation changes
  only its containing header address. Both paths extend the chronological
  list and keep the entire resulting array separate from all payloads.

  Checked claims:
  * The full-stack path doubles the array's capacity.
  * The spare-capacity path retains the original allocation.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays afterMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs canary stack old array ptr buf a : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token} {n d cap k : Nat}
  {s t u : State} {response : State → Option State}

open StackItems (Items withItems withRegion Contents Owned)

variable {items : Items} {count : Nat}

/-- The represented stack owns all its chronological payloads and a
separate header array with room for the stated number of items. -/
def Appended (p : Permissions) (live : Word → Prop) (m : Memory) (array : Word)
    (count : Nat) (items : Items) : Prop :=
  Contents m array items ∧ Owned live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable)
    items ∧ DataAllocation (withItems live items) p array (24 * count)

/-- Relocation and the old-array release keep all payloads and append
the exact top item in an array with twice the original capacity. -/
theorem FullStack.appendItems
    (result : FullStack (withItems live items) sp low stack old array buf ptr items.length cap
      m out bytes)
    (contents : Contents m old items)
    (owned : Owned live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items)
    (frame : Span live (low + 16) 120) (object : Span live stack 24) (pos : 0 < bytes.length)
    (slots : DataAllocation (beforeMove (withItems live items) old items.length)
      p array (48 * items.length))
    (data : DataAllocation (bothArrays (withItems live items) old array items.length)
      p ptr bytes.length) :
    Appended p live out array (2 * items.length) (items ++ [(ptr, bytes)]) := by
  have space : DataAllocation (withItems live items) p array (48 * items.length) :=
    StackItems.restrictFresh slots (fun _ h => .inl h)
  have fresh : DataAllocation (withRegion (withItems live items) array (48 * items.length))
      p ptr bytes.length :=
    StackItems.restrictFresh data (fun _ h => h.imp_left (fun keep => .inl keep))
  have prior := owned.framed frame object result.effects
  refine ⟨contents.append result.earlier prior result.item, ?_⟩
  rw [← Nat.mul_assoc]
  exact owned.appendWithArray pos space fresh

/-- With room in the array the interpreter retains every old payload
and initializes just the header after the old prefix. -/
theorem SpareStack.appendItems
    (result : SpareStack (withItems live items) sp stack array buf ptr items.length count cap
      m out bytes)
    (contents : Contents m array items)
    (owned : Owned live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items)
    (link : Span live (sp - 8) 8) (scratch : Span live (sp + 112#64) 8)
    (object : Span live stack 24) (pos : 0 < bytes.length) (room : items.length < count)
    (slots : DataAllocation (withItems live items) p array (24 * count))
    (data : DataAllocation (spareLive (withItems live items) array count) p ptr bytes.length) :
    Appended p live out array count (items ++ [(ptr, bytes)]) := by
  have prior := owned.protectedReads (m := m) (out := out) fun a k span gap =>
    result.effects a k (span.mono fun _ h => .inl h) (gap _ _ link) (gap _ _ scratch)
      ((gap _ _ object).storeField 8 8 (by decide))
      ((slots.apart span).storeField (24 * items.length) 24 (by omega))
  exact ⟨contents.append (StackItems.headersOfReads result.prior) prior result.item,
    owned.appendWithArray pos slots data⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
