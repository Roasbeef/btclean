import BtcLean.Impl.ISA.X86.EvalPayloadSetup
import BtcLean.Impl.ISA.X86.StackCopyCalls

/-!
  # Storage during x86-64 EvalScript cleanup

  The private copy frame expires after RET. Its incoming link word
  will carry the caller's return address for sized delete.

  Checked claims:
  * The original caller data and both stack allocations stay live.
  * Neither the reader buffer nor the retired frame must survive.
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

variable {more : Word → Prop}

/-- The live set when freeing the reader owns the new header and its bytes. -/
def retained (live : Word → Prop) (low fresh ptr : Word) (n : Nat) : Word → Prop :=
  withBuffer (StackCopy.withHeader
    (fun x => live x ∧ 112 ≤ (x - (low + 16)).toNat) fresh) ptr n

/-- Cleanup keeps the original live ranges outside the retired helper frame. -/
theorem retainPrior (fresh ptr : Word) (n : Nat) (span : Span live a k)
    (gap : DisjointRead (low + 16) 112 a k) :
    Span (retained live low fresh ptr n) a k :=
  ⟨span.1, fun i hi => .inl (.inl ⟨span.2 i hi, gap i hi⟩)⟩

/-- Removing a protected range leaves a fresh allocation fresh. -/
theorem freshPrior (alloc : DataAllocation more p ptr n)
    (included : ∀ x, live x → more x) :
    DataAllocation live p ptr n :=
  ⟨⟨alloc.1.1, alloc.1.2.1, alloc.1.2.2.mono (fun _ h keep => h (included _ keep))⟩,
    alloc.2⟩

/-- The new payload stays protected together with the element header.
Neither new allocation overlaps the buffer being freed. -/
theorem retainStack
    (alloc : StackMove.Allocation (withBuffer live buf n) p fresh)
    (data : DataAllocation (withHeader (withBuffer live buf n) fresh) p ptr n)
    (reader : DataAllocation live p buf n) :
    Span (retained live low fresh ptr n) fresh 24 ∧ Span (retained live low fresh ptr n) ptr n ∧
    DisjointRead buf n fresh 24 ∧ DisjointRead buf n ptr n := by
  have span := bufferLive reader
  let keep := fun x => live x ∧ 112 ≤ (x - (low + 16)).toNat
  have elem : StackMove.Allocation keep p fresh := freshPrior alloc fun _ h => .inl h.1
  have storage : DataAllocation (withHeader keep fresh) p ptr n :=
    freshPrior data fun _ h => h.imp_left (fun hx => .inl hx.1)
  exact ⟨(StackCopy.elementLive elem).mono (fun _ h => .inl h), bufferLive storage,
    (Heap.Fresh.apart alloc span).flip, (data.apart (StackCopy.priorLive fresh span)).flip⟩

/-- Each byte of the released reader allocation lies outside the
ranges that sized delete must preserve. -/
theorem freeReader
    (alloc : StackMove.Allocation (withBuffer live buf n) p fresh)
    (data : DataAllocation (withHeader (withBuffer live buf n) fresh) p ptr n)
    (reader : DataAllocation live p buf n) :
    Span (fun a => ¬retained live low fresh ptr n a) buf n := by
  obtain ⟨_, _, elem, payload⟩ := retainStack (low := low) alloc data reader
  refine ⟨reader.2.1.1, ?_⟩
  intro i hi h
  rcases h with (old | header) | byte
  · exact reader.1.2.2.2 i hi old.1
  · exact (Nat.not_lt_of_ge (elem.flip i hi)) header
  · exact (Nat.not_lt_of_ge (payload.flip i hi)) byte

/-- A delete spill anywhere in the retired helper frame misses both
new allocations and every byte required by the contract. -/
theorem freeFrame
    (alloc : StackMove.Allocation (withBuffer live buf n) p fresh)
    (data : DataAllocation (withHeader (withBuffer live buf n) fresh) p ptr n)
    (child : Span live (low + 16) 112) :
    Span (fun a => ¬retained live low fresh ptr n a) (low + 16) 112 := by
  have old : Span (withBuffer live buf n) (low + 16) 112 := child.mono fun _ h => .inl h
  refine ⟨child.1, ?_⟩
  intro i hi h
  rcases h with (prior | header) | byte
  · have bad := prior.2
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at bad
    omega
  · exact (Nat.not_lt_of_ge (Heap.Fresh.apart alloc old i hi)) header
  · exact (Nat.not_lt_of_ge (data.apart (StackCopy.priorLive fresh old) i hi)) byte

end BtcLean.Impl.ISA.X86.Eval.Payload
