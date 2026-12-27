import BtcLean.Impl.ISA.ScriptStack

/-!
  # A main stack that moves to another table

  This module does not depend on the architecture.

  Checked claims:
  * The items keep their contents if a new table starts with the rows of the old one.
  * After the stores of the capacity and of the address, the header gives the new table and the
    old number of items.
-/

namespace BtcLean.Impl.ISA.ScriptStack

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The memory that a method may change if it can move the table: also the address and the
capacity in the header. -/
def wides (stk main : Word) (slots : Nat) : List (Word × Nat) := (stk, 24) :: ranges stk main slots

variable {m heap : Memory} {main new : Word} {n : Nat} {xs : List Item}

/-- The items keep their contents when the whole table moves. -/
theorem rows_moved (h : Rows m main n xs)
    (same : ∀ i, i < 24 * (n + xs.length) → heap (new + word i) = m (main + word i)) :
    Rows heap new n xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at same
    refine ⟨h.1.moved fun i hi => ?_, ih h.2 fun i hi => same i (by omega)⟩
    have eq := same (24 * (n + xs.length) + i) (by omega)
    simp only [slot, word, BitVec.ofNat_add, BitVec.add_assoc] at eq ⊢
    exact eq

/-- The header after the stores of the capacity and of the address. -/
theorem header_read (m : Memory) (stk a c : Word) :
    readLE (storeLE 8 (storeLE 8 m (stk + 16) c) stk a) stk 8 = a ∧
      readLE (storeLE 8 (storeLE 8 m (stk + 16) c) stk a) (stk + 16) 8 = c ∧
      readLE (storeLE 8 (storeLE 8 m (stk + 16) c) stk a) (stk + 8) 8 = readLE m (stk + 8) 8 := by
  have zero : stk + word 0 = stk := BitVec.add_zero stk
  have one := parts_apart (n := 8) (k := 8) stk (i := 16) (j := 0) (.inr (by decide)) (by decide)
  have two := parts_apart (n := 8) (k := 8) stk (i := 8) (j := 0) (.inr (by decide)) (by decide)
  have three := parts_apart (n := 8) (k := 8) stk (i := 8) (j := 16) (.inl (by decide)) (by decide)
  rw [zero] at one two
  exact ⟨Scan.read_eight _ _ _, (one.read_store _ _).trans (Scan.read_eight _ _ _),
    (two.read_store _ _).trans (three.read_store _ _)⟩

end BtcLean.Impl.ISA.ScriptStack
