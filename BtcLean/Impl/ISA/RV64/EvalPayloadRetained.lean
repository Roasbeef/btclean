import BtcLean.Impl.ISA.RV64.EvalPayloadLarger

/-!
  # Keeping the first stack item during a larger second read

  Checked claims:
  * The released reader allocation may change arbitrarily without
    affecting protected caller reads, the stack header or the item.
  * Both headers and every copied byte retain their original values.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live more : Word → Prop} {m heap out : Memory}
  {base sp guard canary a buf fresh ptr : Word} {r : Nat → Word}
  {bytes : List UInt8} {cap : Nat}

/-- A release outside the live set leaves every original protected
field outside the reader outputs intact. -/
theorem keptAfterRelease (reader : Heap.Fresh live p.readable p.writable 0 0 buf cap)
    (hold : Output.Retained live (slots sp) 112 (sp + -112) 16 (sp + 312) buf cap heap out) :
    Kept live sp heap out := by
  intro x k h
  exact hold _ _ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, reader.apart h.1⟩

/-- Retaining a larger set of live bytes retains its original subset. -/
theorem Kept.prior (h : Kept more sp heap out) (sub : ∀ x, live x → more x) :
    Kept live sp heap out := by
  intro x k span
  exact h _ _ ⟨span.1.mono sub, span.2⟩

/-- A live header outside both frames survives a replacement. -/
theorem Kept.header {start finish limit : Word}
    (keep : Kept live sp heap out) (span : Span live a 24)
    (low : DisjointRead (sp + -112) 112 a 24) (high : DisjointRead sp 1744 a 24)
    (head : Output.Header heap a start finish limit) :
    Output.Header out a start finish limit :=
  head.after fun i fits => keep.external (span.field i 8 fits) (low.field i 8 fits)
    (high.field i 8 fits)

/-- The stack header and its one element do not change when the
second reader call replaces its own smaller allocation. -/
theorem keptStack
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf bytes.length)
    (alloc : StackMove.Allocation (withBuffer live buf bytes.length) p fresh)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf bytes.length) fresh)
      p.readable p.writable 0 0 ptr bytes.length)
    (header : Output.Header heap (r 10) fresh (fresh + 24) (fresh + 24))
    (elem : Output.Holds heap fresh ptr (ptr + word bytes.length) bytes)
    (keep : Kept (withStack live fresh ptr bytes.length) sp heap out) :
    Output.Header out (r 10) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds out fresh ptr (ptr + word bytes.length) bytes := by
  have stack := copy.copy.stackVec
  have child : Span (withBuffer live buf bytes.length) (sp + -112) 112 :=
    copy.copy.frame.mono fun _ h => .inl h
  have caller : Span (withBuffer live buf bytes.length) sp 1744 :=
    copy.reserved.frame.mono fun _ h => .inl h
  obtain ⟨headLive, bytesLive, _⟩ := stackLive reader alloc storage
  refine ⟨keep.header (priorStack _ _ _ stack.1) stack.2.2.2.2 copy.reserved.away.flip header,
    keep.header headLive (Heap.Fresh.apart alloc child).flip
      (Heap.Fresh.apart alloc caller).flip elem.1, ?_⟩
  intro i hi
  have fits : i + 1 ≤ bytes.length := by omega
  have eq := keep.external (bytesLive.field i 1 fits)
    ((storage.apart (StackCopy.priorLive fresh child)).flip.field i 1 fits)
    ((storage.apart (StackCopy.priorLive fresh caller)).flip.field i 1 fits)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (elem.2 i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.Eval.Payload
