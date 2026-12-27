import BtcLean.Impl.ISA.X86.Chain.Tip.UndoEntry
import BtcLean.Impl.ISA.X86.Chain.Tip.TipRun

/-!
  # The frame of `DisconnectTip` on x86-64

  Checked claims:
  * `undo_parts`, `undo_off`, `undo_cover`: the stack of the callees, the saved registers and the
    variables are parts of the stack, do not overlap and cover it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack of the callees. -/
abbrev undoDeep (r : Nat → Word) : Word × Nat := (r 4 - 1045240#64, 1044480)

/-- The variables of the program. -/
abbrev undoLow (r : Nat → Word) : Word × Nat := (r 4 - 760#64, 64)

/-- The shared pointer to the block. -/
abbrev undoPair (r : Nat → Word) : Word × Nat := (r 4 - 696#64, 16)

/-- The vector of transactions that had to leave the pool for disconnected blocks. -/
abbrev undoVector (r : Nat → Word) : Word × Nat := (r 4 - 680#64, 24)

/-- The hash of the last block of the view. -/
abbrev undoBest (r : Nat → Word) : Word × Nat := (r 4 - 648#64, 32)

/-- The hash of the tip. -/
abbrev undoHash (r : Nat → Word) : Word × Nat := (r 4 - 616#64, 32)

/-- The coin view. -/
abbrev undoView (r : Nat → Word) : Word × Nat := (r 4 - 520#64, 456)

/-- The parts of the frame below the saved registers, and the end of the stack. -/
abbrev undoParts (r : Nat → Word) : List (Word × Nat) :=
  [undoLow r, undoPair r, undoVector r, undoBest r, undoHash r, undoView r, (r 4 - 656#64, 8),
    (r 4 - 584#64, 64), (r 4 - 1048568#64, 3328)]

/-- The parts without the coin view. -/
abbrev undoRest (r : Nat → Word) : List (Word × Nat) :=
  [undoLow r, undoPair r, undoVector r, undoBest r, undoHash r, (r 4 - 656#64, 8),
    (r 4 - 584#64, 64), (r 4 - 1048568#64, 3328)]

variable {r : Nat → Word}

/-- They are parts of the stack of the function. -/
theorem undo_parts :
    ∀ q ∈ undoDeep r :: topPart r :: undoParts r, Part q (callStack 1048576 r) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> region

/-- They do not overlap. -/
theorem undo_off : (undoDeep r :: topPart r :: undoParts r).Pairwise Apart := by
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, List.Pairwise.nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> repeat' apply And.intro
  all_goals region

/-- They cover the stack of the function. -/
theorem undo_cover :
    RV64.Chain.Covered (undoDeep r :: topPart r :: undoParts r) (callStack 1048576 r) := by
  have own {q : Word × Nat} (mem : q ∈ undoDeep r :: topPart r :: undoParts r) :
      RV64.Chain.Covered (undoDeep r :: topPart r :: undoParts r) q := .part mem .refl
  have one := (own (q := (r 4 - 1048568#64, 3328)) (by simp)).split (own (q := undoDeep r)
    (by simp)) (by bv_decide)
  have two := one.split (own (q := undoLow r) (by simp)) (by bv_decide)
  have three := two.split (own (q := undoPair r) (by simp)) (by bv_decide)
  have four := three.split (own (q := undoVector r) (by simp)) (by bv_decide)
  have five := four.split (own (q := (r 4 - 656#64, 8)) (by simp)) (by bv_decide)
  have six := five.split (own (q := undoBest r) (by simp)) (by bv_decide)
  have seven := six.split (own (q := undoHash r) (by simp)) (by bv_decide)
  have eight := seven.split (own (q := (r 4 - 584#64, 64)) (by simp)) (by bv_decide)
  have nine := eight.split (own (q := undoView r) (by simp)) (by bv_decide)
  have all := nine.split (own (q := topPart r) (by simp)) (by bv_decide)
  have start : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  rw [callStack, start]
  exact all

end BtcLean.Impl.ISA.X86.Chain
