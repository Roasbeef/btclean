import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # Operands of the operations of a run

  A run of straight-line code computes a list of words. An operation refers to earlier words by
  their number, or it has a constant.

  Checked claims:
  * An operand keeps its value while the list grows.
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word)

/-- A word that an operation uses. -/
inductive Operand where
  /-- The word with this number. -/
  | node (i : Nat)
  /-- A constant. -/
  | const (c : Nat)
  deriving Repr, Inhabited, DecidableEq, Lean.ToExpr

section

variable {α : Type} {words : List α} {w x : α} {i : Nat}

/-- An element by its number. The list has the last element first. -/
def pick (words : List α) (i : Nat) : Option α := words.reverse[i]?

/-- The number of a word does not change. -/
theorem pick_cons (h : pick words i = some x) : pick (w :: words) i = some x := by
  unfold pick at *
  rw [List.reverse_cons]
  exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose ▸ h

/-- The last word. -/
theorem pick_last : pick (w :: words) words.length = some w := by
  unfold pick
  rw [List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

end

variable {words : List Word} {w x : Word}

namespace Operand

/-- The value of an operand. -/
def value (words : List Word) : Operand → Option Word
  | node i => pick words i
  | const c => some (BitVec.ofNat 64 c)

/-- An operand keeps its value. -/
theorem value_cons {a : Operand} (h : a.value words = some x) :
    a.value (w :: words) = some x := by
  cases a with
  | node i => exact pick_cons h
  | const c => exact h

end Operand

end BtcLean.Impl.ISA.Tape
