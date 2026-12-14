import BtcLean.Impl.ISA.X86.EvalPayloadSecond

/-!
  # The protected stack at a second x86-64 reader call

  The second read may replace the old reader buffer. Its live set
  includes the copied item and both allocations it owns.

  Checked claims:
  * The temporary buffer is separate from the live stack.
  * The reader's working area ends immediately below the caller.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)


variable {next : UInt8} {cursor old : Word} {cap : Nat}
  {loop call : State} {suffix : List UInt8}

/-- Both the stack element and its data stay live during another read. -/
def withStack (live : Word → Prop) (fresh ptr : Word) (n : Nat) : Word → Prop :=
  withBuffer (withHeader live fresh) ptr n

/-- After insertion the reader allocation remains separate from both
new stack allocations, even when the next read overwrites every byte. -/
theorem liveStack
    (reader : DataAllocation live p buf n)
    (alloc : StackMove.Allocation (withBuffer live buf n) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live buf n) fresh) p ptr n) :
    DataAllocation (withStack live fresh ptr n) p buf n ∧
      Span (withStack live fresh ptr n) fresh 24 ∧ Span (withStack live fresh ptr n) ptr n := by
  have elem : StackMove.Allocation live p fresh := freshPrior alloc fun _ h => .inl h
  have data : DataAllocation (withHeader live fresh) p ptr n :=
    freshPrior storage fun _ h => h.imp_left .inl
  refine ⟨⟨⟨reader.1.1, reader.1.2.1, reader.1.2.2.1, ?_⟩, reader.2⟩,
    (StackCopy.elementLive elem).mono (fun _ h => .inl h), bufferLive data⟩
  intro i hi h
  have span := bufferLive reader
  rcases h with (prior | header) | byte
  · exact reader.1.2.2.2 i hi prior
  · exact (Nat.not_lt_of_ge (Heap.Fresh.apart alloc span i hi)) header
  · exact (Nat.not_lt_of_ge (storage.apart (StackCopy.priorLive fresh span) i hi)) byte

/-- The reader protects the parent's fields outside its three outputs.
Only the 120 bytes below the parent are needed to separate an item
from the reader, its nested calls and the two possible spill words. -/
def ReadKeeps (live : Word → Prop) (low sp : Word) (m out : Memory) : Prop :=
  ∀ a j, Span live a j → DisjointRead (low + 16) 120 a j →
    DisjointRead (sp + 184#64) 8 a j → DisjointRead (sp + 180#64) 4 a j →
    DisjointRead (sp + 288#64) 24 a j → readLE out a j = readLE m a j

/-- The checked reader result and pushed link preserve the live fields
even if growing the temporary vector releases the old allocation. -/
theorem readKeeps (top : sp = low + 136) (frame : Framed m heap (sp - 8) 8)
    (reader : DataAllocation live p buf cap)
    (keep : Output.Retained (readerLive live low) (slots sp) 88 (sp - 96 - 8) 24
      (sp + 288#64) buf cap heap out) : ReadKeeps live low sp m out := by
  intro a j span child it dst hdr
  refine (keep _ _ ⟨readerSpan span (Output.narrow child (by decide)), ?_,
    ⟨?_, it, dst⟩, hdr, reader.apart span⟩).trans (frame _ _ ?_)
  · rw [bottom top]
    exact child.storeField 16 24 (by decide)
  · change DisjointRead (sp - 96) 88 a j
    rw [Numeric.readerBase top, show low + 40 = low + 16 + 24 from by
      rw [BitVec.add_assoc]; rfl]
    exact child.storeField 24 88 (by decide)
  · rw [show sp - 8 = low + 16 + 112 from by
      rw [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact child.storeField 112 8 (by decide)

/-- Restricting the preserved reads to the original live set recovers
the first reader's caller guarantee. -/
theorem ReadKeeps.prior
    (keep : ReadKeeps (withStack live fresh ptr n) low sp m out) : Kept live low sp m out :=
  fun _ _ span gap => keep _ _ (span.mono (fun _ h => .inl (.inl h)))
    (gap.storeField 16 120 (by decide))

/-- Live external bytes remain unchanged outside the two stack frames. -/
theorem ReadKeeps.external (keep : ReadKeeps live low sp m out) (span : Span live a n)
    (child : DisjointRead (low + 16) 120 a n) (parent : DisjointRead sp 1848 a n) :
    readLE out a n = readLE m a n :=
  keep a n span child (parent.storeField 184 8 (by decide)) (parent.storeField 180 4 (by decide))
    (parent.storeField 288 24 (by decide))

end BtcLean.Impl.ISA.X86.Eval.Payload
