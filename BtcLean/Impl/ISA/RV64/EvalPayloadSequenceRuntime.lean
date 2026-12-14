import BtcLean.Impl.ISA.RV64.EvalPayloadSequencePath

/-!
  # External requests of the RV64 push loop

  Checked claims:
  * Only the reached allocation and copy requests are needed for the first insertion.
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

/-- Each runtime clause is for the same responder. The read and
insertion clauses apply to reached states with the indicated storage.
No response supplies a token, a stack mutation or a Script outcome. -/
structure Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (s : State) : Prop where
  /-- The first token is read into a fresh allocation. -/
  reader : Payload.Runtime p live response (bias + coreRV64EvalScriptBase) sp s
  /-- The first stack-copy helper allocates its array and payload. -/
  alloc : ∀ n, 0 < n → n ≤ 520 →
    Allocations p live response (bias + coreRV64EvalScriptBase) sp n s
  /-- Only a bulk transfer needs a library response. -/
  bulk : ∀ n, 1 < n → n ≤ 520 →
    ∀ buf, Heap.Fresh live p.readable p.writable 0 0 buf n →
    ∀ header, StackMove.Allocation (withBuffer live buf n) p header →
      Memmove.Runtime p (StackCopy.withHeader (withBuffer live buf n) header) fn response
  /-- A later reader can grow the vector at the reached call. -/
  read : ∀ items array count buf cap t,
    Reached p live response (bias + coreRV64EvalScriptBase) fn sp s items array count buf cap t →
    t.pc = bias + coreRV64EvalScriptBase + 372 →
    Store p live t.mem (s.regs 10) items array count buf cap →
    ∀ n, 0 < n → n ≤ 520 → ReaderHeap p (protect live items array count) response
      (bias + coreRV64EvalScriptBase) sp buf cap n t
  /-- Only the allocation, copy and release requests of the selected
  branch need replies after each subsequent reader return. -/
  push : ∀ items array count buf cap t dest bytes u,
    Reached p live response (bias + coreRV64EvalScriptBase) fn sp s items array count buf cap t →
    t.pc = bias + coreRV64EvalScriptBase + 372 →
    0 < List.length bytes → List.length bytes ≤ 520 →
    Read p (protect live items array count) response (bias + coreRV64EvalScriptBase)
      sp buf cap dest bytes.length t u →
    u.pc = bias + coreRV64EvalScriptBase + 400 →
    Output.Holds u.mem (sp + 312) dest (dest + word (max cap bytes.length)) bytes →
    Store p live u.mem (s.regs 10) items array count dest (max cap bytes.length) →
    InsertHeap p (retain live items dest (max cap bytes.length)) response
      (bias + coreRV64EvalScriptBase) fn array dest items.length count bytes.length u
  /-- The final delete can retire the reader allocation and reuse
  the entire helper frame, retaining the payloads and array. -/
  release : ∀ items array count buf cap t,
    Reached p live response (bias + coreRV64EvalScriptBase) fn sp s items array count buf cap t →
    t.pc = bias + coreRV64EvalScriptBase + 11122 →
    Store p live t.mem (s.regs 10) items array count buf cap →
    Span (fun x => ¬retained live sp items array count x) buf cap →
    Span (fun x => ¬retained live sp items array count x) (sp + -112) 112 →
    Releases p (retained live sp items array count) response
      (bias + coreRV64EvalScriptBase) sp buf cap t

/-- The first token requires only its own loader binding and the
available bulk-copy contract, even when later tokens are larger. -/
theorem Runtime.library
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (runtime : Runtime p live response bias fn sp s)
    (member : token ∈ Script.Token.readAll program) (bound : token.data.length ≤ 520) :
    Library p live response bias fn sp r m token.data.length := by
  intro many
  obtain ⟨target, code, slot, low, safe, _⟩ := setup.loader token member many
  exact ⟨target, code, slot, low, safe, runtime.bulk _ many bound⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
