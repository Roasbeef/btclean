import BtcLean.Impl.ISA.X86.EvalDupHandler

/-!
  # The x86-64 OP_DUP array after the temporary is released

  The helper can overwrite its retired scratch and the temporary
  allocation. Every occupied slot remains in the live array.

  Checked claims:
  * Placed.after keeps the relocated headers and the new payload.
  * Placed.append appends the new payload to the ordered items and
    establishes ownership of the doubled array and every payload.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove afterMove)
open Payload (withBuffer FullCalls)
open StackItems (withItems Items Contents Owned)

variable {count n : Nat} {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {bias fn sp low fs canary stack old ptr buf array fresh : Word} {live : Word → Prop}
  {response : State → Option State} {s t u : State} {bytes : List UInt8} {items : Items}

/-- All relocated headers and the appended payload survive the
temporary release outside the scratch area. -/
theorem Placed.after (h : Placed stack old array fresh count bytes m heap)
    (space : Room p live array fresh bytes.length count)
    (pos : 0 < count)
    (span : Span live stack 24) (obj : DisjointRead (low + 16) 120 stack 24)
    (frame : Span live (low + 16) 120)
    (kept : Heap.Preserved (afterMove live array fresh count bytes.length)
      (low + 16) 120 heap out) :
    Placed stack old array fresh count bytes m out := by
  have slots := space.stored.1
  have data := space.stored.2
  have outside := (space.1.apart frame).flip
  have free := (space.2.apart (frame.mono (fun _ h => .inl h))).flip
  have previous : StackItems.Headers heap out array array count :=
    StackItems.headersOfReads fun i k fit =>
      kept _ _ (slots.field i k (by omega)) (outside.field i k (by omega))
  refine ⟨h.1.after ?_, ?_, h.2.2.1.after ?_, ?_⟩
  · intro i hi
    exact kept _ _ (StackCopy.afterMove_prior (span.field i 8 hi)) (obj.field i 8 hi)
  · intro i hi a b c header
    exact previous i hi a b c (h.2.1 i hi a b c header)
  · intro i hi
    exact kept _ _ ((slots.field (24 * count) 24 (by omega)).field i 8 hi)
      ((outside.field (24 * count) 24 (by omega)).field i 8 hi)
  · exact fun i hi => (kept.byte data free hi).trans (h.2.2.2 i hi)

/-- The final occupied slots retain their chronological order and
every old and new payload has independent storage. -/
theorem Placed.append (h : Placed stack old array fresh items.length bytes m out)
    (space : Room p (withItems live items) array fresh bytes.length items.length)
    (contents : Contents m old items)
    (owned : Owned live (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items)
    (frame : Span live (low + 16) 120) (temp : Span live (sp + 736#64) 24)
    (obj : Span live stack 24) (pos : 0 < bytes.length)
    (kept : Effects (withItems live items) low sp stack m out) :
    Payload.Appended p live out array (2 * items.length) (items ++ [(fresh, bytes)]) := by
  have prior := owned.protectedReads (m := m) (out := out) fun a k span gap =>
    kept a k span (gap _ _ frame) (gap _ _ temp) (gap _ _ obj)
  refine ⟨contents.append h.2.1 prior h.2.2, ?_⟩
  rw [← Nat.mul_assoc]
  exact owned.appendWithArray pos space.1 space.2

end BtcLean.Impl.ISA.X86.Eval.Dup
