import BtcLean.Impl.ISA.LoopKept
import BtcLean.Impl.ISA.ScriptStack

/-!
  # The stacks inside btcd's engine

  The engine holds two stack objects, the main stack at offset 288 and the
  altstack at offset 320. The proofs of the stack methods speak about one such
  object, and the proof of the script loop speaks about the whole engine. This
  module translates between the two.

  Checked claims:
  * An engine that holds a stack gives the object for a stack method.
  * The items that a method leaves in the object are again a stack of the
    engine if they were on the stack before.
-/

namespace BtcLean.Impl.ISA.ScriptStack

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop (Stacked)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g stk main depth : Word}
  {I J : Word → Prop} {start m heap : Memory} {slots : Nat} {xs ys : List Item}

/-- The rows of the loop are the records of the object. -/
theorem rows_iff : Loop.Rows m main xs ↔ Rows m main 0 xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    rw [Loop.Rows, Rows, ih, Nat.zero_add]
    exact Iff.rfl

/-- The object of a stack method. -/
theorem Holds.ofStacked (h : Stacked p I m depth main slots xs) (at_ : depth = stk + 8)
    (table : readLE m stk 8 = main) (limit : readLE m (stk + 16) 8 = word slots) :
    Holds m stk main slots xs where
  table := table
  count := at_ ▸ h.1
  limit := limit
  rows := rows_iff.mp h.2.2.1
  room := h.2.1

/-- The stack of the engine after a method. -/
theorem Holds.stacked (h : Holds heap stk main slots ys) (at_ : depth = stk + 8)
    (items : ∀ y ∈ ys, y.At p J heap) : Stacked p J heap depth main slots ys :=
  ⟨at_ ▸ h.count, h.room, rows_iff.mpr h.rows, items⟩

/-- A stack method may change the object. -/
theorem Owned.ofParts (f : GoFrame p H a g I start m) (read : Span p.readable stk 24)
    (write : Span p.writable stk 24) (fixed : Span I stk 8 ∧ Span I (stk + 16) 8)
    (at_ : depth = stk + 8)
    (count : GoOwned p H a I depth 8 m) (array : GoOwned p H a I main (24 * slots) m)
    (apart : DisjointRead depth 8 main (24 * slots))
    (lined : stk.toNat % 8 = 0 ∧ main.toNat % 8 = 0) (small : slots < 2 ^ 31) :
    Owned p H a I stk main slots m where
  fixed := ⟨.input f (by simpa using read.field 0 8 (by decide)) fixed.1,
    .input f (read.field 16 8 (by decide)) fixed.2⟩
  write := write
  count := at_ ▸ count
  array := array
  apart i hi := by
    subst at_
    by_contra! inside
    have none : ¬I (main + word i) := fun mine => by
      have := array.apart _ mine
      rw [show main + word i - main = word i by bv_omega, word, BitVec.toNat_ofNat] at this
      have := array.read.1
      omega
    obtain ⟨o, lt, here⟩ := Hits.offset (r := (stk, 24)) (x := main + word i) inside
    dsimp only at lt here
    by_cases first : o < 8
    · exact none (here ▸ fixed.1.2 o first)
    by_cases last : 16 ≤ o
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le last
      refine none (here ▸ ?_)
      have := fixed.2.2 r (by omega)
      rwa [BitVec.add_assoc, show (16 : Word) + BitVec.ofNat 64 r = word (16 + r) from
        (BitVec.ofNat_add 16 r).symm] at this
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt first)
      have far := apart i hi
      rw [show main + BitVec.ofNat 64 i - (stk + 8) = word r by
        rw [show main + BitVec.ofNat 64 i = stk + (8 + word r) from
          here.symm.trans (congrArg _ (BitVec.ofNat_add 8 r))]
        bv_omega] at far
      simp only [word, BitVec.toNat_ofNat] at far
      omega
  lined := lined
  small := small

end BtcLean.Impl.ISA.ScriptStack
