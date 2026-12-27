import BtcLean.Impl.ISA.RV64.Chain.Tip.Covers
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipRun

/-!
  # The stack frame of `ConnectTip`

  The function starts with the register SP at `r 2`. The frame has 1760 bytes. The callees have the
  stack below it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack of the callees. -/
abbrev applyDeep (r : Nat → Word) : Word × Nat := (r 2 - 1046240#64, 1044480)

/-- The arguments that the program passes on the stack, and other variables. -/
abbrev applyLow (r : Nat → Word) : Word × Nat := (r 2 - 1760#64, 16)

/-- The variables for the log. -/
abbrev applyWords (r : Nat → Word) : Word × Nat := (r 2 - 1744#64, 416)

/-- The hash of the block. -/
abbrev applyHash (r : Nat → Word) : Word × Nat := (r 2 - 1328#64, 32)

/-- The string for this hash. -/
abbrev applyName (r : Nat → Word) : Word × Nat := (r 2 - 1296#64, 32)

/-- The string for the reason. -/
abbrev applyReason (r : Nat → Word) : Word × Nat := (r 2 - 1264#64, 32)

/-- The string for the message. -/
abbrev applyText (r : Nat → Word) : Word × Nat := (r 2 - 1232#64, 32)

/-- A copy of the message. -/
abbrev applyCopy (r : Nat → Word) : Word × Nat := (r 2 - 1200#64, 32)

/-- The values for the message. -/
abbrev applyList (r : Nat → Word) : Word × Nat := (r 2 - 1024#64, 72)

/-- The stream for the message. -/
abbrev applyStream (r : Nat → Word) : Word × Nat := (r 2 - 952#64, 376)

/-- The coin view. -/
abbrev applyView (r : Nat → Word) : Word × Nat := (r 2 - 576#64, 456)

/-- The parts of the frame without the coin view, and the end of the stack. -/
abbrev applyRest (r : Nat → Word) : List (Word × Nat) :=
  [applyLow r, applyWords r, applyHash r, applyName r, applyReason r, applyText r, applyCopy r,
    applyList r, applyStream r, (r 2 - 1168#64, 144), (r 2 - 1048576#64, 2336)]

/-- The parts of the frame below the saved registers, and the end of the stack. -/
abbrev applyParts (r : Nat → Word) : List (Word × Nat) := applyView r :: applyRest r

variable {r : Nat → Word}

/-- They are parts of the stack of the function. -/
theorem apply_parts :
    ∀ q ∈ applyDeep r :: topPart r :: applyParts r, Part q (callStack 1048576 r) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> region

/-- They do not overlap. -/
theorem apply_off : (applyDeep r :: topPart r :: applyParts r).Pairwise Apart := by
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, List.Pairwise.nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> repeat' apply And.intro
  all_goals region

/-- They cover this stack. -/
theorem apply_cover : Covered (applyDeep r :: topPart r :: applyParts r) (callStack 1048576 r) := by
  have own {q : Word × Nat} (mem : q ∈ applyDeep r :: topPart r :: applyParts r) :
      Covered (applyDeep r :: topPart r :: applyParts r) q := .part mem .refl
  have h := (own (q := (r 2 - 1048576#64, 2336)) (by simp)).split (own (q := applyDeep r)
    (by simp)) (by bv_decide)
  have h := h.split (own (q := applyLow r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyWords r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyHash r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyName r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyReason r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyText r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyCopy r) (by simp)) (by bv_decide)
  have h := h.split (own (q := (r 2 - 1168#64, 144)) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyList r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyStream r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyView r) (by simp)) (by bv_decide)
  exact h.split (own (q := topPart r) (by simp)) (by bv_decide)

end BtcLean.Impl.ISA.RV64.Chain
