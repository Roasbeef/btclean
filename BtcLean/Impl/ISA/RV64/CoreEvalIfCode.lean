import BtcLean.Impl.ISA.RV64.CoreEvalDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalTests

/-!
  # The code of OP_IF and OP_NOTIF on RV64

  Both opcodes share one handler. In a branch that runs it tests the top
  element, removes it and notes the position of a false conditional. In every
  branch it counts the new conditional.

  Checked claims:
  * The machine steps around the test, up to the size check of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def ifRaw := isa_region coreRV64EvalScript 2304 46
private def testRaw := isa_region coreRV64EvalScript 11194 118
private def closeRaw := isa_region coreRV64EvalScript 12338 26
private def emptyRaw := isa_region coreRV64EvalScript 15640 20

private def ifCode := ifRaw.val
private def testCode := testRaw.val
private def closeCode := closeRaw.val
private def emptyCode := emptyRaw.val

private def ifSlice : Slice := ⟨2304, ifCode, by decide +kernel, _, by decide +kernel,
  ifRaw.property⟩
private def testSlice : Slice := ⟨11194, testCode, by decide +kernel, _, by decide +kernel,
  testRaw.property⟩
private def closeSlice : Slice := ⟨12338, closeCode, by decide +kernel, _, by decide +kernel,
  closeRaw.property⟩
private def emptySlice : Slice := ⟨15640, emptyCode, by decide +kernel, _, by decide +kernel,
  emptyRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out stop c : Word}
  {r : Nat → Word} {count n : Nat}

/-- The handler reads both ends of the stack. It goes on with the test in a
branch that runs, and else with the count. -/
theorem ifEnter (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = stop) (closed : r 24 = c) :
    CheckedArrives p ⟨evalEntry + 2304, r, m⟩ (fun t =>
      t.pc = (if c == 18446744073709551615#64 then evalEntry + 11194 else evalEntry + 2320) ∧
      (∀ j ∈ 11 :: evalKept, t.regs j = r j) ∧ t.regs 26 = stop ∧ t.regs 13 = out ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  refine enterSlice ifSlice ifCode 0 linked rfl (by decide) fun code ex => ?_
  cases live : c == 18446744073709551615#64
  · rv_steps 1 code ex linked [vecAt, first, last, closed, live, bne] 16
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩
  · rv_steps 2 code ex linked [vecAt, first, last, closed, live, bne] 16
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩

/-- An empty stack is an error in a branch that runs. -/
theorem ifNothing (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (empty : r 26 = r 13) (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 11194, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 19)) := by
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice testSlice testCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex linked [empty, bne, beq_self_eq_true]
  refine enterSlice emptySlice emptyCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- The new branch runs. -/
theorem ifTaken (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = stop) :
    CheckedArrives p ⟨evalEntry + 11302, r, m⟩ (fun t => t.pc = evalEntry + 2320 ∧
      (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 26 = stop ∧ t.regs 13 = out ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  refine enterSlice testSlice testCode 108 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [vecAt, first, last]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩

/-- The new branch does not run. Its position is the number of the open
conditionals. -/
theorem ifClosed (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = stop) (depth : readLE m (sp + 96#64) 8 = c) :
    CheckedArrives p ⟨evalEntry + 12352, r, m⟩ (fun t => t.pc = evalEntry + 2320 ∧
      (∀ j ∈ evalKept, j ≠ 24 → t.regs j = r j) ∧ t.regs 24 = c ∧ t.regs 26 = stop ∧
      t.regs 13 = out ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  refine enterSlice closeSlice closeCode 14 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, vecAt, first, last, depth]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl⟩

/-- The new conditional is counted. -/
theorem ifCounted (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (start : r 13 = out) (ended : r 26 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (depth : readLE m (sp + 96#64) 8 = word n) (few : n < 4000000) :
    CheckedArrives p ⟨evalEntry + 2320, r, m⟩
      (Counted r altHi altLo count (storeLE 8 m (sp + 96#64) (word (n + 1)))) := by
  have at_ : ifSlice.base + 2796408#64 = thirdAt := by decide
  refine enterSlice ifSlice ifCode 16 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, start, ended, alt, altEnd, depth, at_, ratio,
    addSigned (n := n) (k := 1) (by omega), elements out (show count ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
