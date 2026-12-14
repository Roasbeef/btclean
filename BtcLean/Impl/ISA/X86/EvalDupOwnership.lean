import BtcLean.Impl.ISA.X86.EvalDupGrown

/-!
  # Releasing only the x86-64 OP_DUP temporary

  The main array and second payload must remain live after growth.
  The allocation used for the temporary must be separate from both.
  Sized delete may reuse its scratch area below the incoming link.

  Checked claims:
  * The new main vector and its top item have separate owners.
  * The protected bytes exclude all of the temporary allocation
    and the helper frame below the delete link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

open Payload (SpareKept spareLink bufferLive)

open Payload (withBuffer FullCalls)
open StackCopy (bothArrays afterMove)

/-- The two replacement allocations are fresh for the caller,
which already protects the inherited payload. -/
def Room (p : Permissions) (live : Word → Prop) (array fresh : Word) (n : Nat) : Prop :=
  DataAllocation live p array 48 ∧ DataAllocation (withBuffer live array 48) p fresh n

/-- The release keeps both replacement allocations and the caller
outside the 112 bytes below the pushed link. -/
def protectedAfter (live : Word → Prop) (low array fresh : Word) (n : Nat) (x : Word) : Prop :=
  afterMove live array fresh 1 n x ∧ 112 ≤ (x - (low + 16)).toNat

/-- Live regions above or outside the scratch space survive the
release of the temporary. -/
theorem afterSpan (span : Span (afterMove live array fresh 1 n) a k)
    (gap : DisjointRead (low + 16) 112 a k) :
    Span (protectedAfter live low array fresh n) a k :=
  ⟨span.1, fun i hi => ⟨span.2 i hi, gap i hi⟩⟩

/-- The two replacement allocations keep the temporary independent
of all bytes still used by the caller. -/
theorem replacement
    (alloc : DataAllocation (beforeMove live old 1) p ptr n)
    (slots : DataAllocation (beforeMove (withBuffer live ptr n) old 1) p array 48)
    (item : DataAllocation (bothArrays (withBuffer live ptr n) old array 1) p fresh n) :
    Room p live array fresh n ∧ DataAllocation (afterMove live array fresh 1 n) p ptr n := by
  have init : DataAllocation live p ptr n :=
    StackItems.restrictFresh alloc (fun _ h => .inl h)
  have space : DataAllocation live p array 48 :=
    StackItems.restrictFresh slots (fun _ h => .inl (.inl h))
  have top : DataAllocation (withBuffer live array 48) p fresh n :=
    StackItems.restrictFresh item (fun _ h => h.imp_left (fun hx => .inl (.inl hx)))
  have source := bufferLive init
  have dst := slots.apart (source.mono fun _ h => .inl h)
  have data := item.apart (source.mono fun _ h => .inl (.inl h))
  exact ⟨⟨space, top⟩, StackItems.extendFresh (StackItems.extendFresh init dst) data⟩

/-- The temporary and the retired helper frame are both outside
the release live set. -/
theorem free (temp : DataAllocation (afterMove live array fresh 1 n) p ptr n)
    (scratch : Span live (low + 16) 120) :
    Span (fun x => ¬protectedAfter live low array fresh n x) ptr n ∧
    Span (fun x => ¬protectedAfter live low array fresh n x) (low + 16) 112 := by
  refine ⟨temp.1.2.2.mono (fun _ h hx => h hx.1), by have := scratch.1; omega, ?_⟩
  intro i hi protectedByte
  have gap := protectedByte.2
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at gap
  omega

/-- The live set for the delete call includes all occupied headers
and every byte of the new top. -/
theorem Room.stored (space : Room p live array fresh n) :
    Span (afterMove live array fresh 1 n) array 48 ∧
    Span (afterMove live array fresh 1 n) fresh n :=
  ⟨(bufferLive space.1).mono (fun _ h => .inl h), bufferLive space.2⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
