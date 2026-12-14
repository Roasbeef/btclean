import BtcLean.Impl.ISA.RV64.EvalPayloadTwo

/-!
  # Protecting the stack item as the next reader allocation grows

  The reader may release its old allocation after copying new data.
  Its own frame remains live during this call. The stack header and
  its payload must survive both heap functions.

  Checked claims:
  * Both new stack allocations are protected. The reader buffer is
    outside that set and can be overwritten on release.
  * The two heap functions and script suffix still meet the reader's
    input conditions after the first insertion.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard data fresh ptr buf fn a : Word} {m : Memory} {r : Nat → Word}
  {entry copied loop : State} {n k off width : Nat}

/-- The original live ranges, stack element header and copied bytes.
The reader's previous allocation is excluded. -/
def withStack (live : Word → Prop) (fresh ptr : Word) (n : Nat) : Word → Prop :=
  withBuffer (StackCopy.withHeader live fresh) ptr n

/-- Extending the live set with the stack retains every old live span. -/
theorem priorStack (fresh ptr : Word) (n : Nat) (span : Span live a k) :
    Span (withStack live fresh ptr n) a k :=
  span.mono fun _ h => .inl (.inl h)

/-- The two newly protected spans do not overlap the old reader
allocation, so the release contract may overwrite that entire buffer. -/
theorem stackLive
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf n)
    (alloc : StackMove.Allocation (withBuffer live buf n) p fresh)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf n) fresh)
      p.readable p.writable 0 0 ptr n) :
    Span (withStack live fresh ptr n) fresh 24 ∧ Span (withStack live fresh ptr n) ptr n ∧
    Heap.Fresh (withStack live fresh ptr n) p.readable p.writable 0 0 buf n := by
  have elem : StackMove.Allocation live p fresh := freshPrior alloc fun _ h => .inl h
  have data : Heap.Fresh (StackCopy.withHeader live fresh) p.readable p.writable 0 0 ptr n :=
    freshPrior storage fun _ h => h.imp_left .inl
  have old := bufferLive reader
  have headGap := Heap.Fresh.apart alloc old
  have dataGap := storage.apart (StackCopy.priorLive fresh old)
  refine ⟨(StackCopy.elementLive elem).mono (fun _ h => .inl h), bufferLive data,
    ⟨reader.1.1, reader.1.2.1, reader.1.2.2.1, ?_⟩, reader.2⟩
  intro i hi h
  rcases h with (prev | header) | byte
  · exact reader.1.2.2.2 i hi prev
  · exact (Nat.not_lt_of_ge (headGap i hi)) header
  · exact (Nat.not_lt_of_ge (dataGap i hi)) byte

/-- The original allocator and delete entry remain mapped for the
next reader. Both stack allocations belong to the new live set. -/
theorem Inputs.next (env : Inputs p live m base sp guard data k)
    (first : Allocated p live response base sp buf n ⟨base, r, m⟩ entry)
    (insert : Insertion p live response base fn sp buf fresh ptr n entry copied)
    (trace : CheckedTrace p copied loop) (fits : off + width ≤ k) :
    Inputs p (withStack live fresh ptr n) loop.mem base sp guard (data + word off) width := by
  have mapped {addr : Word} {code : Array (BitVec 8)}
      (image : Text.Mapped addr code m) (ex : TextAccess p addr code.size)
      (span : Span live addr code.size) : Text.Mapped addr code loop.mem := by
    unfold Allocated at first
    exact trace.mapped (insert.mapped (first.mapped image ex span) ex span) ex.2
  exact ⟨priorStack _ _ _ env.caller, priorStack _ _ _ env.child, env.aligned,
    priorStack _ _ _ (env.script.field off width fits), priorStack _ _ _ env.key,
    priorStack _ _ _ env.reader,
    ⟨priorStack _ _ _ env.alloc.1, mapped env.alloc.2.1 env.alloc.2.2 env.alloc.1, env.alloc.2.2⟩,
    priorStack _ _ _ env.release.1, mapped env.release.2.1 env.release.2.2 env.release.1,
    env.release.2.2⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
