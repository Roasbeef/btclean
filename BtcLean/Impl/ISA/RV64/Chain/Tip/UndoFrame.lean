import BtcLean.Impl.ISA.RV64.Chain.Tip.Covers
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRun

/-!
  # The frame of Core's `DisconnectTip` on RV64

  The frame has 912 bytes. The function and its callees use one mebibyte of the stack.

  Checked claims:
  * `undo_cover`: the parts of the frame and the stack of the callees cover the whole range.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack of the callees. -/
abbrev undoDeep (r : Nat → Word) : Word × Nat := (r 2 - 1045392#64, 1044480)

/-- The variables of the program. -/
abbrev undoLow (r : Nat → Word) : Word × Nat := (r 2 - 912#64, 168)

/-- The shared pointer to the block. -/
abbrev undoPair (r : Nat → Word) : Word × Nat := (r 2 - 744#64, 16)

/-- The vector of transactions that had to leave the pool for disconnected blocks. -/
abbrev undoVector (r : Nat → Word) : Word × Nat := (r 2 - 728#64, 24)

/-- The hash of the last block of the view. -/
abbrev undoBest (r : Nat → Word) : Word × Nat := (r 2 - 704#64, 32)

/-- The hash of the tip. -/
abbrev undoHash (r : Nat → Word) : Word × Nat := (r 2 - 672#64, 32)

/-- The coin view. -/
abbrev undoView (r : Nat → Word) : Word × Nat := (r 2 - 576#64, 456)

/-- The parts of the frame below the saved registers, and the end of the stack. -/
abbrev tipUndoRanges (r : Nat → Word) : List (Word × Nat) :=
  [undoLow r, undoPair r, undoVector r, undoBest r, undoHash r, undoView r, (r 2 - 640#64, 64),
    (r 2 - 1048576#64, 3184)]

/-- The parts without the coin view. -/
abbrev undoRest (r : Nat → Word) : List (Word × Nat) :=
  [undoLow r, undoPair r, undoVector r, undoBest r, undoHash r, (r 2 - 640#64, 64),
    (r 2 - 1048576#64, 3184)]

variable {r : Nat → Word}

/-- They are parts of the stack of the function. -/
theorem undo_parts :
    ∀ q ∈ undoDeep r :: topPart r :: tipUndoRanges r, Part q (callStack 1048576 r) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> region

/-- They do not overlap. -/
theorem undo_off : (undoDeep r :: topPart r :: tipUndoRanges r).Pairwise Apart := by
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, List.Pairwise.nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> repeat' apply And.intro
  all_goals region

/-- They cover this stack. -/
theorem undo_cover : Covered (undoDeep r :: topPart r :: tipUndoRanges r)
    (callStack 1048576 r) := by
  have own {q : Word × Nat} (mem : q ∈ undoDeep r :: topPart r :: tipUndoRanges r) :
      Covered (undoDeep r :: topPart r :: tipUndoRanges r) q := .part mem .refl
  have one := (own (q := (r 2 - 1048576#64, 3184)) (by simp)).split (own (q := undoDeep r)
    (by simp)) (by bv_decide)
  have two := one.split (own (q := undoLow r) (by simp)) (by bv_decide)
  have three := two.split (own (q := undoPair r) (by simp)) (by bv_decide)
  have four := three.split (own (q := undoVector r) (by simp)) (by bv_decide)
  have five := four.split (own (q := undoBest r) (by simp)) (by bv_decide)
  have six := five.split (own (q := undoHash r) (by simp)) (by bv_decide)
  have seven := six.split (own (q := (r 2 - 640#64, 64)) (by simp)) (by bv_decide)
  have eight := seven.split (own (q := undoView r) (by simp)) (by bv_decide)
  exact eight.split (own (q := topPart r) (by simp)) (by bv_decide)

end BtcLean.Impl.ISA.RV64.Chain
