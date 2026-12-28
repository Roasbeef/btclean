import BtcLean.Impl.ISA.RV64.Chain.Tip.Covers
import BtcLean.Impl.ISA.X86.Chain.Tip.TipRun

/-!
  # The frame of `ConnectTip` on x86-64

  The program pushes six registers and takes 1432 bytes below them. Its callees have the stack
  below that.

  Checked claims:
  * `apply_parts`, `apply_off`, `apply_cover`: the stack of the callees, the saved registers and the
    variables are parts of the stack, do not overlap and cover it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack of the callees. -/
abbrev applyDeep (r : Nat → Word) : Word × Nat := (r 4 - 1045960#64, 1044480)

/-- The variables of the program. -/
abbrev applyLow (r : Nat → Word) : Word × Nat := (r 4 - 1480#64, 64)

/-- The hash of the block. -/
abbrev applyHash (r : Nat → Word) : Word × Nat := (r 4 - 1288#64, 32)

/-- The string for this hash. -/
abbrev applyName (r : Nat → Word) : Word × Nat := (r 4 - 1256#64, 32)

/-- The string for the reason. -/
abbrev applyReason (r : Nat → Word) : Word × Nat := (r 4 - 1224#64, 32)

/-- The string for the message. -/
abbrev applyText (r : Nat → Word) : Word × Nat := (r 4 - 1192#64, 32)

/-- A copy of the message. -/
abbrev applyCopy (r : Nat → Word) : Word × Nat := (r 4 - 1160#64, 32)

/-- The number of the values for the message, and the address of their list. -/
abbrev applyHead (r : Nat → Word) : Word × Nat := (r 4 - 1000#64, 16)

/-- The values for the message. -/
abbrev applyList (r : Nat → Word) : Word × Nat := (r 4 - 984#64, 72)

/-- The stream for the message. -/
abbrev applyStream (r : Nat → Word) : Word × Nat := (r 4 - 904#64, 376)

/-- The coin view. -/
abbrev applyView (r : Nat → Word) : Word × Nat := (r 4 - 520#64, 456)

/-- The parts of the frame without the coin view, and the end of the stack. -/
abbrev applyRest (r : Nat → Word) : List (Word × Nat) :=
  [applyLow r, (r 4 - 1416#64, 128), applyHash r, applyName r, applyReason r, applyText r,
    applyCopy r, (r 4 - 1128#64, 128), applyHead r, applyList r, (r 4 - 912#64, 8),
    applyStream r, (r 4 - 528#64, 8), (r 4 - 1048568#64, 2608)]

/-- The parts of the frame below the saved registers, and the end of the stack. -/
abbrev applyParts (r : Nat → Word) : List (Word × Nat) := applyView r :: applyRest r

variable {r : Nat → Word}

/-- They are parts of the stack of the function. -/
theorem apply_parts :
    ∀ q ∈ applyDeep r :: topPart r :: applyParts r, Part q (callStack 1048576 r) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> region

/-- They do not overlap. -/
theorem apply_off : (applyDeep r :: topPart r :: applyParts r).Pairwise Apart := by
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, List.Pairwise.nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat' apply And.intro
  all_goals region

/-- They cover the stack of the function. -/
theorem apply_cover :
    RV64.Chain.Covered (applyDeep r :: topPart r :: applyParts r) (callStack 1048576 r) := by
  have own {q : Word × Nat} (mem : q ∈ applyDeep r :: topPart r :: applyParts r) :
      RV64.Chain.Covered (applyDeep r :: topPart r :: applyParts r) q := .part mem .refl
  have h := (own (q := (r 4 - 1048568#64, 2608)) (by simp)).split (own (q := applyDeep r)
    (by simp)) (by bv_decide)
  have h := h.split (own (q := applyLow r) (by simp)) (by bv_decide)
  have h := h.split (own (q := (r 4 - 1416#64, 128)) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyHash r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyName r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyReason r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyText r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyCopy r) (by simp)) (by bv_decide)
  have h := h.split (own (q := (r 4 - 1128#64, 128)) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyHead r) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyList r) (by simp)) (by bv_decide)
  have h := h.split (own (q := (r 4 - 912#64, 8)) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyStream r) (by simp)) (by bv_decide)
  have h := h.split (own (q := (r 4 - 528#64, 8)) (by simp)) (by bv_decide)
  have h := h.split (own (q := applyView r) (by simp)) (by bv_decide)
  have all := h.split (own (q := topPart r) (by simp)) (by bv_decide)
  have start : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  rw [callStack, start]
  exact all

end BtcLean.Impl.ISA.X86.Chain
