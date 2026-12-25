import BtcLean.Impl.ISA.RV64.CoreEvalAround
import BtcLean.Impl.ISA.RV64.CoreEvalClosed
import BtcLean.Impl.ISA.RV64.CoreEvalFrame
import BtcLean.Impl.ISA.RV64.CoreEvalSite

/-!
  # A changed list of open conditionals on RV64

  Checked claims:
  * `EvalHold.branch`, `Between.branch`: the state is in place for a new
    list of conditionals if X24 holds the position of the first false one
    and the frame holds their number.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ConditionStack ExecState)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {k : Nat}
  {s : ExecState} {L : Layout} {g r : Nat → Word} {bits : List Bool} {n : Nat}

/-- The first false conditional is one of the open ones. -/
theorem firstFalse_le (size : bits.length = n + 1) :
    ∀ k, (ConditionStack.ofList bits).firstFalse = some k → k ≤ n := by
  intro k first
  have lt := (List.findIdx?_eq_some_iff_findIdx_eq.mp first).1
  rw [List.length_reverse] at lt
  omega

/-- Only X24 depends on the conditionals. -/
theorem EvalHold.branch (hold : EvalHold (E.during s L) r)
    (kept : ∀ j ∈ evalKept, j ≠ 24 → g j = r j) (closed : g 24 = closedWord (.ofList bits)) :
    EvalHold (E.during { s with conditions := bits } L) g := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, -, r27⟩ := hold.all
  simp only [EvalHold, EvalCall.live, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  exact ⟨(kept 2 (by decide) (by decide)).trans r2, (kept 3 (by decide) (by decide)).trans r3,
    (kept 4 (by decide) (by decide)).trans r4, (kept 9 (by decide) (by decide)).trans r9,
    (kept 18 (by decide) (by decide)).trans r18, (kept 19 (by decide) (by decide)).trans r19,
    (kept 21 (by decide) (by decide)).trans r21, (kept 22 (by decide) (by decide)).trans r22,
    (kept 23 (by decide) (by decide)).trans r23, closed,
    (kept 27 (by decide) (by decide)).trans r27⟩

/-- Only the slot for their number changes in the frame. -/
theorem Between.branch (fixed : EvalFixed p H lib S base start cell E) (exec : EvalExec S E)
    (h : Between H S base start E mine k m s L)
    (keep : Changes (spots E.sp [(96#64, 8)]) m heap)
    (depth : readLE heap (E.sp + 96#64) 8 = word (ConditionStack.ofList bits).size) :
    Between H S base start E mine k heap { s with conditions := bits } L := by
  have skip (o : Word) (far : SlotsApart (96#64, 8) (o, 8)) :
      readLE heap (E.sp + o) 8 = readLE m (E.sp + o) 8 :=
    keep.read (Clear.apart (r := (E.sp + o, 8)) (List.forall_mem_map.mpr
      (List.forall_mem_singleton.mpr far.spots)))
  refine h.frame (qs := []) fixed exec (by simpa using keep) (by decide) (by decide) (by simp)
    ((skip 48#64 (by decide)).trans ?_) depth ((skip 72#64 (by decide)).trans h.stage.count)
    rfl rfl h.within
  exact h.stage.cells (48#64, 8, (E.during s L).codeStart) (by simp [EvalCall.cells])

end BtcLean.Impl.ISA.RV64.CoreEval
