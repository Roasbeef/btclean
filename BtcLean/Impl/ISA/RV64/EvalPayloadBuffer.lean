import BtcLean.Impl.ISA.RV64.EvalCopyReturn
import BtcLean.Impl.ISA.RV64.EvalPayloadCall
import BtcLean.Impl.ISA.RV64.EvalPayloadPush
import BtcLean.Impl.ISA.RV64.StackCopyLive

/-!
  # Keeping the reader buffer live until the RV64 stack copy returns

  The original source is live while the stack helper allocates and
  copies its element. After the copy, only the element header, stack
  payload and live ranges outside the retired frame need protection.

  Checked claims:
  * Fresh storage adds a nonwrapping live span for the allocation.
  * The caller's original ranges and both stack allocations remain
    protected during interpreter cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live more : Word → Prop} {buf fresh ptr a sp : Word} {n k : Nat}

/-- The live set extended by a single allocation of n bytes. -/
def withBuffer (live : Word → Prop) (ptr : Word) (n : Nat) (x : Word) : Prop :=
  live x ∨ (x - ptr).toNat < n

/-- The buffer allocated by the linked call lies in the extended live set. -/
theorem bufferLive (alloc : Heap.Fresh live p.readable p.writable 0 0 buf n) :
    Span (withBuffer live buf n) buf n := by
  refine ⟨alloc.2.1.1, ?_⟩
  intro i hi
  right
  have := alloc.2.2.2.1
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The live set when freeing the reader owns the new header and its bytes. -/
def retained (live : Word → Prop) (sp fresh ptr : Word) (n : Nat) : Word → Prop :=
  withBuffer (StackCopy.withHeader
    (fun x => live x ∧ 112 ≤ (x - (sp + -112)).toNat) fresh) ptr n

/-- Cleanup keeps the original live ranges outside the retired helper frame. -/
theorem retainPrior (fresh ptr : Word) (n : Nat) (span : Span live a k)
    (gap : DisjointRead (sp + -112) 112 a k) :
    Span (retained live sp fresh ptr n) a k :=
  ⟨span.1, fun i hi => .inl (.inl ⟨span.2 i hi, gap i hi⟩)⟩

/-- Removing a protected range leaves a fresh allocation fresh. -/
theorem freshPrior (alloc : Heap.Fresh more p.readable p.writable 0 0 ptr n)
    (included : ∀ x, live x → more x) :
    Heap.Fresh live p.readable p.writable 0 0 ptr n :=
  ⟨⟨alloc.1.1, alloc.1.2.1, alloc.1.2.2.mono (fun _ h keep => h (included _ keep))⟩,
    alloc.2⟩

/-- The new payload stays protected together with the element header.
Neither new allocation overlaps the buffer being freed. -/
theorem retainStack
    (alloc : StackMove.Allocation (withBuffer live buf n) p fresh)
    (data : Heap.Fresh (StackCopy.withHeader (withBuffer live buf n) fresh)
      p.readable p.writable 0 0 ptr n) (reader : Heap.Fresh live p.readable p.writable 0 0 buf n) :
    Span (retained live sp fresh ptr n) fresh 24 ∧ Span (retained live sp fresh ptr n) ptr n ∧
    DisjointRead buf n fresh 24 ∧ DisjointRead buf n ptr n := by
  have span := bufferLive reader
  let keep := fun x => live x ∧ 112 ≤ (x - (sp + -112)).toNat
  have elem : StackMove.Allocation keep p fresh := freshPrior alloc fun _ h => .inl h.1
  have storage : Heap.Fresh (StackCopy.withHeader keep fresh) p.readable p.writable 0 0 ptr n :=
    freshPrior data fun _ h => h.imp_left (fun hx => .inl hx.1)
  exact ⟨(StackCopy.elementLive elem).mono (fun _ h => .inl h), bufferLive storage,
    (Heap.Fresh.apart alloc span).flip, (data.apart (StackCopy.priorLive fresh span)).flip⟩

/-- Each byte of the released reader allocation lies outside the
ranges that sized delete must preserve. -/
theorem freeReader
    (alloc : StackMove.Allocation (withBuffer live buf n) p fresh)
    (data : Heap.Fresh (StackCopy.withHeader (withBuffer live buf n) fresh)
      p.readable p.writable 0 0 ptr n) (reader : Heap.Fresh live p.readable p.writable 0 0 buf n) :
    Span (fun a => ¬retained live sp fresh ptr n a) buf n := by
  obtain ⟨_, _, elem, payload⟩ := retainStack (sp := sp) alloc data reader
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
    (data : Heap.Fresh (StackCopy.withHeader (withBuffer live buf n) fresh)
      p.readable p.writable 0 0 ptr n) (child : Span live (sp + -112) 112) :
    Span (fun a => ¬retained live sp fresh ptr n a) (sp + -112) 112 := by
  have old : Span (withBuffer live buf n) (sp + -112) 112 := child.mono fun _ h => .inl h
  refine ⟨child.1, ?_⟩
  intro i hi h
  rcases h with (prior | header) | byte
  · have bad := prior.2
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at bad
    omega
  · exact (Nat.not_lt_of_ge (Heap.Fresh.apart alloc old i hi)) header
  · exact (Nat.not_lt_of_ge (data.apart (StackCopy.priorLive fresh old) i hi)) byte

end BtcLean.Impl.ISA.RV64.Eval.Payload
