import BtcLean.Impl.ISA.X86.VerifyStackBeforeNull
import BtcLean.Impl.ISA.X86.EvalInitialSlots
import BtcLean.Impl.ISA.Core.StackItemsBackedFrame

/-!
  # Destructor slots with null items on x86-64

  The verifier's destructor reads a pointer from every slot and an
  allocation limit only from slots that own a payload. A null slot
  may therefore hold any item whose data pointer is zero.

  Checked claims:
  * Represented stack contents supply every value read by the destructor.
  * A null final header extends the occupied range without a payload.
  * Protected writes preserve the remaining slots.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {keep : Word → Prop} {m out : Memory} {sp slot ptr : Word}
  {bytes : List UInt8}

/-- The destructor's view of an ordered range of slots. -/
def Slots (m : Memory) : Word → Items → Prop
  | _, [] => True
  | slot, (ptr, bytes) :: rest => readLE m slot 8 = ptr ∧
    (bytes ≠ [] → readLE m (slot + 16) 8 = ptr + word bytes.length) ∧
    Slots m (slot + 24) rest

private theorem next (slot : Word) (i : Nat) :
    slot + 24 + word i = slot + word (24 + i) := by
  rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

/-- The represented headers contain both kinds of destructor input. -/
theorem slotsOf {items : Items} (h : Contents m slot items) : Slots m slot items := by
  induction items generalizing slot with
  | nil => trivial
  | cons item rest ih => exact ⟨h.head.1.1, fun _ => h.head.1.2.2, ih h.tail⟩

/-- One null header can be added at the occupied end. -/
theorem Slots.appendNull {items : Items} (h : Slots m slot items)
    (empty : readLE m (slot + word (24 * items.length)) 8 = 0) :
    Slots m slot (items ++ [(0, [])]) := by
  induction items generalizing slot with
  | nil => exact ⟨by simpa [word] using empty, fun ne => absurd rfl ne, trivial⟩
  | cons item rest ih =>
    refine ⟨h.1, h.2.1, ih h.2.2 ?_⟩
    rw [next, Nat.add_comm, ← Nat.mul_succ]
    exact empty

/-- Equality of all header reads transports the destructor's inputs. -/
theorem Slots.after {items : Items} (h : Slots m slot items)
    (same : ∀ i k, i + k ≤ 24 * items.length →
      readLE out (slot + word i) k = readLE m (slot + word i) k) : Slots out slot items := by
  induction items generalizing slot with
  | nil => trivial
  | cons item rest ih =>
    rw [List.length_cons] at same
    refine ⟨?_, fun ne => ?_, ih h.2.2 fun i k fit => ?_⟩
    · have eq := same 0 8 (by omega)
      rw [show slot + word 0 = slot from BitVec.add_zero slot] at eq
      exact eq.trans h.1
    · exact (same 16 8 (by omega)).trans (h.2.1 ne)
    rw [next]
    exact same _ _ (by omega)

/-- The caller and allocator retain all unvisited headers while each
nonempty payload stays disjoint from the protected range. -/
structure Remaining (p : Permissions) (keep : Word → Prop) (sp : Word) (m : Memory)
    (slot : Word) (items : Items) : Prop where
  /-- Null items have null pointers and all others own their payloads. -/
  backed : Backed keep (GetOp.UserPermit p.readable) (GetOp.UserPermit p.writable) items
  /-- The unvisited headers hold the destructor's inputs. -/
  slots : Slots m slot items
  /-- The machine can represent the stopping address. -/
  fits : slot.toNat + 24 * items.length < 2 ^ 64
  /-- Every remaining header is readable. -/
  read : UserSpan p.readable slot (24 * items.length)
  /-- Runtime responses retain the headers. -/
  held : Span keep slot (24 * items.length)
  /-- The link and the caller's spills do not overwrite the array. -/
  apart : DisjointRead (sp + 1864#64) 104 slot (24 * items.length)

/-- Advancing over one item retains the range beyond it. -/
theorem Remaining.after {rest : Items} (h : Remaining p keep sp m slot ((ptr, bytes) :: rest))
    (kept : Retained (withItems keep rest) sp m out) :
    Remaining p keep sp out (slot + 24) rest := by
  have fit := h.fits
  rw [List.length_cons] at fit
  have step : (slot + 24).toNat = slot.toNat + 24 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (show slot.toNat + 24 < 2 ^ 64 by omega)
  have bound : 24 + 24 * rest.length ≤ 24 * ((ptr, bytes) :: rest).length := by
    rw [List.length_cons]
    omega
  have space := h.held.field 24 _ bound
  have gap := h.apart.field 24 _ bound
  refine ⟨h.backed.tail, h.slots.2.2.after fun i k hi => ?_, by omega,
    h.read.field 24 _ bound, space, gap⟩
  exact kept _ _ ((prior rest space).field i k hi) (gap.field i k hi)

end BtcLean.Impl.ISA.X86.Verify
