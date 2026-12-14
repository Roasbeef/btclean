import BtcLean.Impl.ISA.X86.EvalPayloadExisting
import BtcLean.Impl.ISA.X86.EvalPayloadFinish

/-!
  # The two x86-64 stack items at reader cleanup

  The old singleton header has already been retired. The live
  objects needed for a final sized delete are the original
  caller, both stack payloads and the 48-byte array. The caller
  allows the reader and the nested helper frame to change.

  Checked claims:
  * Each occupied stack item and the full array remain protected.
  * No byte in the reader capacity or 112-byte scratch area is protected.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation afterMove)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs err ret data stop canary cursor a : Word}
  {buf fresh ptr dest array address : Word} {op next : UInt8} {token item : Script.Token}
  {tail rest bytes payload : List UInt8} {n k j cap : Nat} {s t u v w : State}
  {response : State → Option State}

/-- The reader can be freed without losing either stack item.
The expired helper frame can also be overwritten. -/
def retainedPair (live : Word → Prop) (low ptr array address : Word) (n k : Nat)
    (x : Word) : Prop :=
  afterMove (withBuffer live ptr n) array address 1 k x ∧ 112 ≤ (x - (low + 16)).toNat

/-- A caller span outside the helper frame remains protected. -/
theorem pairPrior (ptr array address : Word) (n k : Nat)
    (span : Span live a j) (gap : DisjointRead (low + 16) 112 a j) :
    Span (retainedPair live low ptr array address n k) a j :=
  ⟨span.1, fun i hi => ⟨.inl (.inl (.inl (span.2 i hi))), gap i hi⟩⟩

/-- The retired helper frame is available to the runtime. -/
theorem pairFreeFrame (ptr array address : Word) (n k : Nat)
    (frame : Span live (low + 16) 112) :
    Span (fun x => ¬retainedPair live low ptr array address n k x) (low + 16) 112 := by
  refine ⟨frame.1, ?_⟩
  intro i hi h
  have gap := h.2
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at gap
  omega

/-- Both headers and the full contents of both payloads survive
release of the reader at its capacity, even when its length is smaller. -/
theorem pairStorage (frame : Span live (low + 16) 112)
    (first : DataAllocation live p ptr n)
    (reader : DataAllocation (withBuffer live ptr n) p dest cap)
    (larger : DataAllocation (keeping live ptr dest n cap) p array 48)
    (second : DataAllocation (withBuffer (keeping live ptr dest n cap) array 48)
      p address k) :
    let keep := retainedPair live low ptr array address n k
    Span keep ptr n ∧ Span keep array 48 ∧ Span keep address k ∧
    Span (fun x => ¬keep x) dest cap := by
  have prior : Span (keeping live ptr dest n cap) (low + 16) 112 :=
    frame.mono fun _ h => .inl (.inl h)
  have temp := bufferLive reader
  have slots : DataAllocation (withBuffer live ptr n) p array 48 :=
    freshPrior larger fun _ h => .inl h
  have bytes : DataAllocation (withBuffer (withBuffer live ptr n) array 48) p address k :=
    freshPrior second fun _ h => h.imp_left .inl
  refine ⟨⟨first.2.1.1, fun i hi =>
    ⟨.inl (.inl ((bufferLive first).2 i hi)), (first.apart frame).flip i hi⟩⟩,
    ⟨larger.2.1.1, fun i hi =>
      ⟨.inl ((bufferLive slots).2 i hi), (larger.apart prior).flip i hi⟩⟩,
    ⟨second.2.1.1, fun i hi =>
      ⟨(bufferLive bytes).2 i hi, (second.apart (prior.mono fun _ h => .inl h)).flip i hi⟩⟩,
    ⟨reader.2.1.1, ?_⟩⟩
  intro i hi h
  rcases h.1 with (old | header) | byte
  · exact reader.1.2.2.2 i hi old
  · exact (Nat.not_lt_of_ge (larger.apart temp i hi)) header
  · exact (Nat.not_lt_of_ge (second.apart (temp.mono fun _ x => .inl x) i hi)) byte

end BtcLean.Impl.ISA.X86.Eval.Payload
