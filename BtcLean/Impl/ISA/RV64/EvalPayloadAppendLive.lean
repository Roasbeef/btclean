import BtcLean.Impl.ISA.RV64.EvalPayloadSecondCopy
import BtcLean.Impl.ISA.RV64.StackCopyGrowth

/-!
  # Protecting the two payloads during the RV64 stack expansion

  The first payload stays in its allocation. The second lies in
  the reader, which can have more capacity than occupied bytes.
  The old one-element header is only needed until relocation.

  Checked claims:
  * The first payload and reader remain live and separate from the
    old stack header throughout the second insertion.
  * Both allocations are disjoint from the stack and caller frames.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t u v : State} {cap n k : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

/-- The caller owns the first payload and all the reader's capacity
after the old array is released. -/
def appending (live : Word → Prop) (ptr dest : Word) (n cap : Nat) : Word → Prop :=
  withBuffer (withBuffer live ptr n) dest cap

/-- Every original live span survives extension with the two buffers. -/
theorem appendPrior (ptr dest : Word) (n cap : Nat) (span : Span live a k) :
    Span (appending live ptr dest n cap) a k :=
  span.mono fun _ h => .inl (.inl h)

/-- The old array can be released without releasing either payload.
The caller can still read the entire reader allocation, including
any excess capacity left from the first read. -/
theorem appendStorage
    (alloc : StackMove.Allocation (withBuffer live buf n) p fresh)
    (storage : Heap.Fresh (StackCopy.withHeader (withBuffer live buf n) fresh)
      p.readable p.writable 0 0 ptr n)
    (reader : Heap.Fresh (withStack live fresh ptr n) p.readable p.writable 0 0 dest cap) :
    Heap.Fresh (appending live ptr dest n cap) p.readable p.writable 0 0 fresh 24 ∧
    Heap.Fresh live p.readable p.writable 0 0 ptr n ∧
    Heap.Fresh (withBuffer live ptr n) p.readable p.writable 0 0 dest cap ∧
    Span (appending live ptr dest n cap) ptr n ∧
    Span (appending live ptr dest n cap) dest cap := by
  have old : StackMove.Allocation live p fresh := freshPrior alloc fun _ h => .inl h
  have data : Heap.Fresh live p.readable p.writable 0 0 ptr n :=
    freshPrior storage fun _ h => .inl (.inl h)
  have out : Heap.Fresh (withBuffer live ptr n) p.readable p.writable 0 0 dest cap :=
    freshPrior reader fun _ h => h.imp_left .inl
  have gap := storage.apart (StackCopy.elementLive alloc)
  have sep := reader.apart ((StackCopy.elementLive old).mono (fun _ h => .inl h))
  refine ⟨⟨⟨old.1.1, old.1.2.1, old.1.2.2.1, ?_⟩, old.2⟩, data, out,
    (bufferLive data).mono (fun _ h => .inl h), bufferLive out⟩
  intro i hi h
  rcases h with (prev | first) | second
  · exact old.1.2.2.2 i hi prev
  · exact (Nat.not_lt_of_ge (gap i hi)) first
  · exact (Nat.not_lt_of_ge (sep i hi)) second

end BtcLean.Impl.ISA.RV64.Eval.Payload
