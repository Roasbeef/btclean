import BtcLean.Impl.ISA.RV64.EvalPayloadAgain

/-!
  # The first stack element across a second GetScriptOp call

  Checked claims:
  * The reader may change the entire reader buffer and its length.
  * The stack vector, element header, copied bytes and the caller's
    protected external reads are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out : Memory}
  {base sp guard canary a buf fresh ptr : Word} {r : Nat → Word}
  {bytes : List UInt8} {n cap : Nat}

/-- A read outside both frames and the reader allocation cannot see
any of the reader's stores. -/
theorem reusedRead
    (keep : Output.Preserved (slots sp) 112 (sp + 312) buf cap heap out)
    (low : DisjointRead (sp + -112) 112 a n) (high : DisjointRead sp 1744 a n)
    (sep : DisjointRead buf cap a n) :
    readLE out a n = readLE heap a n :=
  keep _ _ ⟨clearSlots low high, high.storeField 312 24 (by decide), sep⟩

/-- The reader preserves all three words in a header outside both
frames and the reader allocation. -/
theorem reusedHeader {start stop limit : Word}
    (keep : Output.Preserved (slots sp) 112 (sp + 312) buf cap heap out)
    (low : DisjointRead (sp + -112) 112 a 24) (high : DisjointRead sp 1744 a 24)
    (sep : DisjointRead buf cap a 24) (head : Output.Header heap a start stop limit) :
    Output.Header out a start stop limit :=
  head.after fun i fits => reusedRead keep (low.field i 8 fits) (high.field i 8 fits)
    (sep.field i 8 fits)

/-- For the original reader allocation every protected external read
outside the stack header still sees just the interpreter initialization. -/
theorem CopiedReads.reused (h : CopiedReads live r sp m heap)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf cap)
    (keep : Output.Preserved (slots sp) 112 (sp + 312) buf cap heap out) :
    CopiedReads live r sp m out := by
  intro x k span low high obj
  exact (reusedRead keep low high (reader.apart span)).trans (h x k span low high obj)

/-- A second reader call that fits the original allocation cannot
overwrite either stack header or any copied byte of the first payload. -/
theorem reusedStack
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf bytes.length)
    (alloc : StackMove.Allocation (withBuffer live buf bytes.length) p fresh)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf bytes.length) fresh)
      p.readable p.writable 0 0 ptr bytes.length)
    (header : Output.Header heap (r 10) fresh (fresh + 24) (fresh + 24))
    (elem : Output.Holds heap fresh ptr (ptr + word bytes.length) bytes)
    (keep : Output.Preserved (slots sp) 112 (sp + 312) buf bytes.length heap out) :
    Output.Header out (r 10) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds out fresh ptr (ptr + word bytes.length) bytes := by
  have stack := copy.copy.stackVec
  have child : Span (withBuffer live buf bytes.length) (sp + -112) 112 :=
    copy.copy.frame.mono fun _ h => .inl h
  have caller : Span (withBuffer live buf bytes.length) sp 1744 :=
    copy.reserved.frame.mono fun _ h => .inl h
  obtain ⟨_, _, headSep, elemSep⟩ := retainStack (sp := sp) alloc storage reader
  refine ⟨reusedHeader keep stack.2.2.2.2 copy.reserved.away.flip
      (reader.apart stack.1) header,
    reusedHeader keep (Heap.Fresh.apart alloc child).flip
      (Heap.Fresh.apart alloc caller).flip headSep elem.1, ?_⟩
  intro i hi
  have fits : i + 1 ≤ bytes.length := by omega
  have eq := reusedRead keep
    ((storage.apart (StackCopy.priorLive fresh child)).flip.field i 1 fits)
    ((storage.apart (StackCopy.priorLive fresh caller)).flip.field i 1 fits)
    (elemSep.field i 1 fits)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (elem.2 i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.Eval.Payload
