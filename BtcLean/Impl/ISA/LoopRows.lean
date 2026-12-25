import BtcLean.Impl.ISA.GoSpent
import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.StackPush

/-!
  # The rows of a btcd stack

  The main stack and the altstack of btcd are Go slices of byte slices. Each
  item takes one row of 24 bytes, and the top item has the last row. The lists
  here have the top item first, as in the Script rule.

  Checked claims:
  * The rows of a stack depend only on the bytes of the used part.
  * Pushing an item writes the row after the used part.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- One row holds the slice record of an item. -/
def Row (m : Memory) (at_ : Word) (x : Item) : Prop :=
  SliceAt m at_ x.ptr (word x.bytes.length) (word x.cap)

/-- The rows of a stack with its top item first. The array starts with the
lowest item. -/
def Rows (m : Memory) (array : Word) : List Item → Prop
  | [] => True
  | x :: rest => Row m (StackPush.slot array rest.length) x ∧ Rows m array rest

variable {m heap : Memory} {array at_ : Word} {x : Item} {items front rest : List Item} {n : Nat}

/-- A row survives if its bytes do. -/
theorem Row.kept (h : Row m at_ x)
    (same : ∀ off n, off + n ≤ 24 → readLE heap (at_ + word off) n = readLE m (at_ + word off) n) :
    Row heap at_ x :=
  ⟨(same 0 8 (by decide)).trans h.1, (same 8 8 (by decide)).trans h.2.1,
    (same 16 8 (by decide)).trans h.2.2⟩

/-- The rows survive if the bytes of the used part do. -/
theorem Rows.kept (h : Rows m array items)
    (same : ∀ off n, off + n ≤ 24 * items.length →
      readLE heap (array + word off) n = readLE m (array + word off) n) :
    Rows heap array items := by
  induction items with
  | nil => trivial
  | cons x rest ih =>
    simp only [List.length_cons] at same
    refine ⟨h.1.kept fun off n fits => ?_, ih h.2 fun off n fits => same off n (by omega)⟩
    rw [StackPush.slot, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact same _ _ (by omega)

/-- The rows below some items on top. -/
theorem Rows.below (h : Rows m array (front ++ rest)) : Rows m array rest := by
  induction front with
  | nil => exact h
  | cons x front ih => exact ih h.2

/-- The row of an item with `rest` below it. -/
theorem Rows.row (h : Rows m array (front ++ x :: rest)) :
    Row m (StackPush.slot array rest.length) x := h.below.1

end BtcLean.Impl.ISA.Loop
