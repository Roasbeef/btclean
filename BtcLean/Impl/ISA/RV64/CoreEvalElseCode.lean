import BtcLean.Impl.ISA.RV64.CoreEvalClosed
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The code of OP_ELSE and OP_ENDIF on RV64

  OP_ELSE changes only the position of the first false conditional, which is
  in X24. OP_ENDIF also lowers the number of open conditionals.

  Checked claims:
  * `elseOpen`: with an open conditional X24 changes as
    `ConditionStack.toggleTop` does.
  * `endOpen`: the two numbers change as `ConditionStack.popBack` does.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ConditionStack)
open CoreSpend

set_option maxRecDepth 65536

private def elseRaw := isa_region coreRV64EvalScript 2516 56
private def toggleRaw := isa_region coreRV64EvalScript 11188 6
private def endRaw := isa_region coreRV64EvalScript 4416 48

private def elseCode := elseRaw.val
private def toggleCode := toggleRaw.val
private def endCode := endRaw.val

private def elseSlice : Slice := ⟨2516, elseCode, by decide +kernel, _, by decide +kernel,
  elseRaw.property⟩
private def toggleSlice : Slice := ⟨11188, toggleCode, by decide +kernel, _, by decide +kernel,
  toggleRaw.property⟩
private def endSlice : Slice := ⟨4416, endCode, by decide +kernel, _, by decide +kernel,
  endRaw.property⟩

variable {p : Permissions} {m : Memory} {sp altHi altLo vec out : Word}
  {r : Nat → Word} {count n : Nat} {c : ConditionStack}

/-- One less than a count. -/
theorem count_pred (small : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.truncate 32
    (word (n + 1) + 18446744073709551615#64)) = word n := by
  rw [show word (n + 1) = word n + 1#64 from (X86.Counts.add n 1).symm, BitVec.add_assoc]
  exact (congrArg _ (congrArg _ (BitVec.add_zero _))).trans (X86.Counts.signed small)

/-- A positive count is not zero. -/
theorem count_succ_ne (small : n < 2 ^ 31) : (word (n + 1) == 0#64) = false := by
  rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by decide)]
  simp

/-- OP_ELSE with an open conditional. -/
theorem elseOpen (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (depth : readLE m (sp + 96#64) 8 = word c.size) (size : c.size = n + 1) (few : n ≤ 4000000)
    (closed : r 24 = closedWord c) (inside : ∀ k, c.firstFalse = some k → k ≤ n) :
    CheckedArrives p ⟨evalEntry + 2516, r, m⟩ (fun t =>
      t.pc = evalEntry + 484 ∧ (∀ j ∈ evalKept, j ≠ 24 → t.regs j = r j) ∧
      t.regs 24 = closedWord c.toggleTop ∧ t.regs 25 = altHi ∧
      t.regs 26 = altLo ∧ t.regs 12 = word count ∧ t.regs 20 = third ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : elseSlice.base + 2796196#64 = thirdAt := by decide
  rw [size] at depth
  have deep := count_succ_ne (n := n) (by omega)
  have less := count_pred (n := n) (by omega)
  refine enterSlice elseSlice elseCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, vecAt, first, last, alt, altEnd, depth, deep, bne]
  cases state : c.firstFalse with
  | none =>
    have now : closedWord c = 18446744073709551615#64 := by rw [closedWord, state]; rfl
    have after : closedWord c.toggleTop = word n := by
      rw [closedWord, ConditionStack.toggleTop, state]
      simp [size]
    rw [now] at closed
    rv_steps 2 code ex room [top, vecAt, first, last, depth, less, closed, at_, ratio, bne,
      beq_self_eq_true, elements out (show count ≤ 10000000 by omega)]
    refine enterSlice toggleSlice toggleCode 0 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room []
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], after.symm, rfl, rfl,
      rfl, rfl, rfl⟩
  | some k =>
    have now : closedWord c = word k := by rw [closedWord, state]; rfl
    have le := inside k state
    have other := closed_ne_none (n := k) (by omega)
    have test : (word k == word n) = decide (k = n) := X86.Counts.same (by omega) (by omega)
    rw [now] at closed
    rv_steps 1 code ex room [top, vecAt, first, last, depth, less, closed, at_, ratio, bne, other,
      elements out (show count ≤ 10000000 by omega)]
    by_cases same : k = n
    · have after : closedWord c.toggleTop = 18446744073709551615#64 := by
        rw [closedWord, ConditionStack.toggleTop, state]
        simp [size, same]
      rw [decide_eq_true same] at test
      rv_steps 2 code ex room [closed, test, bne]
      exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], after.symm, rfl, rfl,
        rfl, rfl, rfl⟩
    · have after : closedWord c.toggleTop = word k := by
        rw [closedWord, ConditionStack.toggleTop, state]
        simp [size, same, state]
      rw [decide_eq_false same] at test
      rv_steps 1 code ex room [closed, test, bne]
      exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply],
        closed.trans after.symm, rfl, rfl, rfl, rfl, rfl⟩

/-- OP_ENDIF with an open conditional. -/
theorem endOpen (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (depth : readLE m (sp + 96#64) 8 = word c.size) (size : c.size = n + 1) (few : n ≤ 4000000)
    (closed : r 24 = closedWord c) (inside : ∀ k, c.firstFalse = some k → k ≤ n) :
    CheckedArrives p ⟨evalEntry + 4416, r, m⟩ (fun t =>
      t.pc = evalEntry + 484 ∧ (∀ j ∈ evalKept, j ≠ 24 → t.regs j = r j) ∧
      t.regs 24 = closedWord c.popBack ∧ t.regs 25 = altHi ∧
      t.regs 26 = altLo ∧ t.regs 12 = word count ∧ t.regs 20 = third ∧
      t.mem = storeLE 8 m (sp + 96#64) (word c.popBack.size)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : endSlice.base + 2794296#64 = thirdAt := by decide
  rw [size] at depth
  have deep := count_succ_ne (n := n) (by omega)
  have less := count_pred (n := n) (by omega)
  have popped : c.popBack.size = n := by simp [ConditionStack.popBack, size]
  rw [popped]
  refine enterSlice endSlice endCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, alt, altEnd, depth, deep, less, at_, ratio, bne]
  cases state : c.firstFalse with
  | none =>
    have now : closedWord c = 18446744073709551615#64 := by rw [closedWord, state]; rfl
    have after : closedWord c.popBack = 18446744073709551615#64 := by
      rw [closedWord, ConditionStack.popBack, state]
      rfl
    have test := closed_ne_none (n := n) (by omega)
    rw [now] at closed
    rv_steps 1 code ex room [top, closed, BEq.comm.trans test, bne,
      elements out (show count ≤ 10000000 by omega)]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply],
      closed.trans after.symm, rfl, rfl, rfl, rfl, rfl⟩
  | some k =>
    have now : closedWord c = word k := by rw [closedWord, state]; rfl
    have le := inside k state
    have test : (word k == word n) = decide (k = n) := X86.Counts.same (by omega) (by omega)
    rw [now] at closed
    by_cases same : k = n
    · have after : closedWord c.popBack = 18446744073709551615#64 := by
        rw [closedWord, ConditionStack.popBack, state]
        simp [size, same]
      rw [decide_eq_true same] at test
      rv_steps 2 code ex room [top, closed, test, bne,
        elements out (show count ≤ 10000000 by omega)]
      exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], after.symm, rfl, rfl,
        rfl, rfl, rfl⟩
    · have after : closedWord c.popBack = word k := by
        rw [closedWord, ConditionStack.popBack, state]
        simp [size, same]
      rw [decide_eq_false same] at test
      rv_steps 1 code ex room [top, closed, test, bne,
        elements out (show count ≤ 10000000 by omega)]
      exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply],
        closed.trans after.symm, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
