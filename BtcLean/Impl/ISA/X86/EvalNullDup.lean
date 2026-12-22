import BtcLean.Impl.ISA.X86.EvalDupFull
import BtcLean.Impl.ISA.X86.EvalInitialSlots

/-!
  # OP_DUP growth with occupied null slots

  When the client doubles a full stack, a null payload moves with
  its header. Its slot contributes to the count without requiring
  any allocation for the payload.

  Checked claims:
  * Growth preserves the occupied null slots and appends a fresh copy.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove afterMove)
open Payload (withBuffer FullCalls)
open StackItems (withItems Items Contents Backed)

variable {count n : Nat} {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {bias fn sp low fs canary stack old ptr buf array fresh : Word} {live : Word → Prop}
  {response : State → Option State} {s t u : State} {bytes : List UInt8} {items : Items}

/-- A checked relocation and positive copy append one backed payload
without requiring storage for earlier null slots. -/
theorem Placed.appendBacked (h : Placed stack old array fresh items.length bytes m out)
    (space : Room p (withItems live items) array fresh bytes.length items.length)
    (contents : Contents m old items)
    (owned : Backed live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items)
    (frame : Span live (low + 16) 120) (temp : Span live (sp + 736#64) 24)
    (obj : Span live stack 24) (pos : 0 < bytes.length)
    (kept : Effects (withItems live items) low sp stack m out) :
    Payload.Initial.Entries p live out array (2 * items.length) (items ++ [(fresh, bytes)]) := by
  have prior := owned.protectedReads (m := m) (out := out) fun a k span gap =>
    kept a k span (gap _ _ frame) (gap _ _ temp) (gap _ _ obj)
  refine ⟨contents.append h.2.1 prior h.2.2, ?_⟩
  rw [← Nat.mul_assoc]
  exact owned.appendWithArray pos space.1 space.2

end BtcLean.Impl.ISA.X86.Eval.Dup
