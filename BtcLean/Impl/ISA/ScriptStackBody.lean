import BtcLean.Impl.ISA.ScriptStack

/-!
  # The records of a btcd script stack while its length is wrong

  A routine that removes an item from the middle of a stack stores a small
  length first, then it copies the records, and at the end it stores the final
  length. In between the array still holds a list of items.

  Checked claims:
  * The records stay in place when the length changes.
  * The copy of the upper records removes one item.
  * With the right length the array and the header hold the items.
-/

namespace BtcLean.Impl.ISA.ScriptStack

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The array of the stack object at `stk` holds the items, whatever its
length says. -/
structure Body (m : Memory) (stk main : Word) (slots : Nat) (xs : List Item) : Prop where
  /-- The address of the array. -/
  table : readLE m stk 8 = main
  /-- The number of slots. -/
  limit : readLE m (stk + 16) 8 = word slots
  /-- The items. -/
  rows : Rows m main 0 xs
  /-- The items fit in the array. -/
  room : xs.length ≤ slots

variable {p : Permissions} {C : GoAssert} {H : GoHeap} {a : StackArea} {I : Word → Prop}
  {m heap : Memory} {stk main : Word} {slots cost : Nat} {x : Item} {xs hi lo : List Item}
  {rs : List (Word × Nat)}

/-- The records of a stack. -/
theorem Holds.body (h : Holds m stk main slots xs) : Body m stk main slots xs :=
  ⟨h.table, h.limit, h.rows, h.room⟩

namespace Body

/-- The lower items. -/
theorem rest (h : Body m stk main slots (hi ++ lo)) : Body m stk main slots lo where
  table := h.table
  limit := h.limit
  rows := (rows_append.mp h.rows).2
  room := by have room := h.room; rw [List.length_append] at room; omega

/-- The records during steps that spare the address of the array, its size and
the items. -/
theorem after (h : Body m stk main slots xs) (o : Owned p H a I stk main slots m)
    (e : GoEffect p C H a.sp rs cost m heap)
    (header : Clear rs stk 8 ∧ Clear rs (stk + 16) 8)
    (items : Clear rs main (24 * xs.length)) : Body heap stk main slots xs where
  table := (e.read o.fixed.1.2.1 header.1).trans h.table
  limit := (e.read o.fixed.2.2.1 header.2).trans h.limit
  rows := h.rows.after e (by
    have room := h.room
    rw [slot_zero]
    simpa [word] using o.array.safe.field 0 (24 * xs.length) (by omega)) (by rwa [slot_zero])
  room := h.room

/-- The records after a store to the length. -/
theorem count (h : Body m stk main slots xs) (o : Owned p H a I stk main slots m)
    (e : GoEffect p C H a.sp [(stk + 8, 8)] cost m heap) : Body heap stk main slots xs := by
  have room := h.room
  have low := parts_apart stk (i := 0) (n := 8) (j := 8) (k := 8) (.inl (by decide)) (by decide)
  have high := parts_apart stk (i := 16) (n := 8) (j := 8) (k := 8) (.inr (by decide)) (by decide)
  rw [show stk + word 0 = stk from BitVec.add_zero stk] at low
  have far := (o.away 0 xs.length (by omega)).storeField 8 8 (by decide)
  rw [slot_zero] at far
  exact h.after o e ⟨.single low, .single high⟩ (.single far)

/-- The records together with the right length. -/
theorem holds (h : Body m stk main slots xs) (count : readLE m (stk + 8) 8 = word xs.length) :
    Holds m stk main slots xs := ⟨h.table, count, h.limit, h.rows, h.room⟩

/-- The records above an item move down by one slot, and the item is gone. -/
theorem close (h : Body m stk main slots (hi ++ x :: lo)) (o : Owned p H a I stk main slots m)
    (e : GoEffect p C H a.sp [(slot main lo.length, 24 * hi.length)] cost m heap)
    (moved : ∀ i, i < 24 * hi.length →
      heap (slot main lo.length + word i) = m (slot main (lo.length + 1) + word i)) :
    Body heap stk main slots (hi ++ lo) := by
  have room := h.room
  simp only [List.length_append, List.length_cons] at room
  have away := (o.away lo.length hi.length (by omega)).flip
  have low := away.field 0 8 (by decide)
  rw [show stk + BitVec.ofNat 64 0 = stk from BitVec.add_zero stk] at low
  refine ⟨(e.read o.fixed.1.2.1 (.single low)).trans h.table,
    (e.read o.fixed.2.2.1 (.single (away.field 16 8 (by decide)))).trans h.limit,
    h.rows.close moved fun i hi' => ?_, by rw [List.length_append]; omega⟩
  have apart := (blocks_apart o (d := 0) (j := lo.length) (e := lo.length) (i := hi.length)
    (by omega) (by omega))
  rw [slot_zero] at apart
  refine e.kept _ ?_ fun r mem => ?_
  · exact o.array.safe.2 i (by omega)
  obtain rfl := List.mem_singleton.mp mem
  exact apart i hi'

end Body

end BtcLean.Impl.ISA.ScriptStack
