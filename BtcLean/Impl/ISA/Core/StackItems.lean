import BtcLean.Impl.ISA.Core.Heap
import BtcLean.Impl.ISA.Core.Filled

/-!
  # The payloads owned by a Core stack

  List order follows insertion order. Each vector owns its nonempty
  payload separately from the caller and every later item. The
  outer header and array capacity stay with the caller so that the
  same contents can be moved into a larger allocation.

  Checked claims:
  * Every payload is live in the extended set.
  * The first payload is outside the live storage of the remaining stack.
  * The next item starts 24 bytes after the first.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

/-- Pair each payload pointer with the bytes stored there, in push order. -/
abbrev Items := List (Word × List UInt8)

/-- Keep the caller's storage and every byte of each stack payload. -/
def withItems (live : Word → Prop) (items : Items) (x : Word) : Prop :=
  live x ∨ ∃ item ∈ items, (x - item.1).toNat < item.2.length

/-- Each nonempty payload is a fresh allocation outside the original
live set and all later payloads, ready for deletion in push order. -/
def Owned (live readable writable : Word → Prop) : Items → Prop
  | [] => True
  | (ptr, data) :: rest =>
    0 < data.length ∧
    Heap.Fresh (withItems live rest) readable writable 0 0 ptr data.length ∧
    Owned live readable writable rest

/-- Every occupied vector has exact capacity and stores the given bytes. -/
def Contents (m : Memory) (array : Word) (items : Items) : Prop :=
  ∀ i (hi : i < items.length),
    Output.Holds m (array + word (24 * i)) items[i].1 (items[i].1 + word items[i].2.length)
      items[i].2

variable {items rest : Items} {ptr array old addr : Word}
  {bytes : List UInt8} {m out : Memory} {live more readable writable : Word → Prop}
  {n k : Nat}

/-- Extending the live set retains each original span. -/
theorem prior (items : Items) (h : Span live addr n) : Span (withItems live items) addr n :=
  h.mono fun _ hx => .inl hx

/-- A smaller caller live set gives a smaller extended live set. -/
theorem mono (sub : ∀ x, live x → more x) {x : Word} (h : withItems live items x) :
    withItems more items x :=
  h.imp_left (sub x)

/-- A fresh allocation stays fresh when fewer bytes are protected. -/
theorem restrictFresh (h : Heap.Fresh live readable writable 0 0 addr n)
    (sub : ∀ x, more x → live x) : Heap.Fresh more readable writable 0 0 addr n :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.mono fun x hx hy => hx (sub x hy)⟩, h.2⟩

/-- The empty stack has no allocation obligations. -/
theorem Owned.nil : Owned live readable writable [] := True.intro

/-- The first payload is nonempty and separate from all later items. -/
theorem Owned.head (h : Owned live readable writable ((ptr, bytes) :: rest)) :
    0 < bytes.length ∧ Heap.Fresh (withItems live rest) readable writable 0 0 ptr bytes.length :=
  ⟨h.1, h.2.1⟩

/-- Dropping the first allocation preserves ownership of the remaining payloads. -/
theorem Owned.tail (h : Owned live readable writable ((ptr, bytes) :: rest)) :
    Owned live readable writable rest := h.2.2

/-- Every represented payload is a fresh allocation outside the caller's live set. -/
theorem Owned.fresh (h : Owned live readable writable items)
    (member : (ptr, bytes) ∈ items) :
    Heap.Fresh live readable writable 0 0 ptr bytes.length := by
  induction items with
  | nil => simp at member
  | cons entry rest ih =>
    obtain ⟨a, data⟩ := entry
    rcases List.mem_cons.mp member with eq | later
    · cases eq
      exact restrictFresh h.head.2 fun _ hx => .inl hx
    exact ih h.tail later

/-- The extended live set contains every full payload interval. -/
theorem Owned.span (h : Owned live readable writable items)
    (member : (ptr, bytes) ∈ items) : Span (withItems live items) ptr bytes.length := by
  have fit := (h.fresh member).2.1.1
  refine ⟨fit, ?_⟩
  intro i hi
  refine .inr ⟨(ptr, bytes), member, ?_⟩
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- Empty contents impose no condition on the array address. -/
theorem Contents.nil : Contents m array [] := by
  intro i hi
  simp at hi

/-- The first vector begins at the array pointer. -/
theorem Contents.head (h : Contents m array ((ptr, bytes) :: rest)) :
    Output.Holds m array ptr (ptr + word bytes.length) bytes := by
  have result := h 0 (by simp)
  rw [show word (24 * 0) = 0#64 from rfl, BitVec.add_zero] at result
  exact result

/-- After the first vector the suffix begins at the next 24-byte slot. -/
theorem Contents.tail (h : Contents m array ((ptr, bytes) :: rest)) :
    Contents m (array + 24) rest := by
  intro i hi
  have result := h (i + 1) (by simpa)
  rw [Nat.mul_succ, Nat.add_comm (24 * i), word, BitVec.ofNat_add, ← BitVec.add_assoc] at result
  exact result

end BtcLean.Impl.ISA.Core.StackItems
