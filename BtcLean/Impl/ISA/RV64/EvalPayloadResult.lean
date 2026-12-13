import BtcLean.Impl.ISA.RV64.EvalPayloadBuffer

/-!
  # External reads and stack data after the RV64 interpreter returns

  Checked claims:
  * The original stack now has one element with exactly the token bytes.
  * Only the specified output fields change outside the interpreter,
    its child frame and the caller's stack header in live memory.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap mem out : Memory}
  {r : Nat → Word} {base sp guard canary buf fresh ptr : Word} {bytes : List UInt8}

/-- The one-item stack and caller output fields match the checked copy,
including every byte of its nonempty payload. -/
def Result (live : Word → Prop) (r : Nat → Word) (sp fresh ptr : Word)
    (bytes : List UInt8) (m out : Memory) : Prop :=
  Output.Header out (r 10) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds out fresh ptr (ptr + word bytes.length) bytes ∧
    Eval.Copy.Effects live r sp m out

/-- The status write and reader buffer release keep both stack headers,
the copied bytes and all external live reads outside the output fields. -/
theorem resultAfter {final : Memory}
    (env : Eval.Copy.Inputs p live m r base sp guard canary)
    (before : AfterRead r m heap sp) (read : Kept live sp heap mem)
    (keep : Eval.Copy.Kept live sp (r 10) mem out)
    (header : Output.Header out (r 10) fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds out fresh ptr (ptr + word bytes.length) bytes)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf bytes.length)
    (alloc : StackMove.Allocation (withBuffer live buf bytes.length) p fresh)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf bytes.length) fresh)
      p.readable p.writable 0 0 ptr bytes.length)
    (kept : Tokenizer.Keeps (retained live sp fresh ptr bytes.length)
      (clearError (r 16) out) final) :
    Result live r sp fresh ptr bytes m final := by
  obtain ⟨element, data, _, _⟩ := retainStack (sp := sp) alloc storage reader
  have stk := retainPrior fresh ptr bytes.length env.copy.stackVec.1
    env.copy.stackVec.2.2.2.2
  obtain ⟨h, v⟩ := Numeric.clearStack (err := r 16) header item (by
    intro nz
    obtain ⟨span, sep⟩ := env.reserved.status nz
    have extended : Span (withBuffer live buf bytes.length) (r 16) 4 :=
      span.mono fun _ ok => .inl ok
    exact ⟨sep, alloc.1.apart extended, storage.1.apart (StackCopy.priorLive fresh extended)⟩)
  refine ⟨h.after (fun i hi => kept.read (stk.field i 8 hi)),
    ⟨v.1.after (fun i hi => kept.read (element.field i 8 hi)), ?_⟩, ?_⟩
  · intro i hi
    exact (kept _ (data.2 i hi)).trans (v.2 i hi)
  · intro a k span child parent obj
    refine (kept.read (retainPrior fresh ptr bytes.length span child)).trans ?_
    exact Eval.Copy.effects (fun x n live' low high =>
      (read.external live' low high).trans (before x n low high)) keep a k span child parent obj

end BtcLean.Impl.ISA.RV64.Eval.Payload
