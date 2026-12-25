import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The code of OP_CODESEPARATOR on RV64

  The loop tests for OP_CODESEPARATOR before it looks at the branch, because
  a policy forbids the opcode in every branch. In a branch that runs it then
  jumps two instructions behind the entry of the jump table.

  Checked claims:
  * `separatorTest`: without the policy both branches go on.
  * `separatorStart`, `separatorStore`: the handler stores the position of
    the script reader and the index of the opcode, and reaches the size
    check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def storeRaw := isa_region coreRV64EvalScript 5188 42

private def storeCode := storeRaw.val

private def storeSlice : Slice :=
  ⟨5188, storeCode, by decide +kernel, _, by decide +kernel, storeRaw.property⟩

variable {p : Permissions} {m : Memory} {sp altHi altLo vec out c v flags cur exec : Word}
  {r : Nat → Word} {count n i : Nat}

/-- The distance of OP_CODESEPARATOR to the first disabled opcode is large. -/
private theorem distance : 27 <
    (BitVec.signExtend 64 (BitVec.truncate 32 (word 171 + 18446744073709551490#64))).toNat := by
  decide

/-- The loop passes the policy test. The next address depends on the branch. -/
theorem separatorTest (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (code : r 11 = word 171) (counted : r 14 = word n) (few : n ≤ 201)
    (closed : r 24 = c) (version : r 21 = v) (flagsAt : readLE m (sp + 56#64) 8 = flags)
    (policy : flags >>> 16 &&& 1#64 = 0#64)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 734, r, m⟩ (fun t =>
      t.pc = (if c == 18446744073709551615#64 then evalEntry + 5192 else evalEntry + 806) ∧
      (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 25 = altHi ∧ t.regs 26 = altLo ∧
      t.regs 13 = altHi ∧ t.regs 14 = altLo ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 734 = Piece.loop.base + 498 by decide]
  have same : (word 171 == 171#64) = true := by decide
  by_cases base : v = 0
  · cases live : c == 18446744073709551615#64
    · rv_steps 6 linked ex room [top, code, counted, closed, version, base, flagsAt, policy, first,
        last, live, signedUpTo (n := n) (k := 201) (by omega) (by decide), few, distance, same, bne,
        beq_self_eq_true] 570
      exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl,
        rfl⟩
    · rv_steps 7 linked ex room [top, code, counted, closed, version, base, flagsAt, policy, first,
        last, live, signedUpTo (n := n) (k := 201) (by omega) (by decide), few, distance, same, bne,
        beq_self_eq_true] 570
      exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl,
        rfl⟩
  · have other : (v == 0#64) = false := by simpa using base
    cases live : c == 18446744073709551615#64
    · rv_steps 5 linked ex room [top, code, counted, closed, version, other, first,
        last, live, signedUpTo (n := n) (k := 201) (by omega) (by decide), few, distance, same, bne,
        beq_self_eq_true] 570
      exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl,
        rfl⟩
    · rv_steps 6 linked ex room [top, code, counted, closed, version, other, first,
        last, live, signedUpTo (n := n) (k := 201) (by omega) (by decide), few, distance, same, bne,
        beq_self_eq_true] 570
      exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl,
        rfl⟩

/-- In a branch that does not run the loop counts the elements itself. -/
theorem separatorSkipped (linked : Linked p m)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 2048)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 806, r, m⟩ (fun t =>
      t.pc = evalEntry + 484 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 25 = r 25 ∧
      t.regs 26 = r 26 ∧ t.regs 12 = word count ∧ t.regs 20 = third ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 806 = Piece.loop.base + 570 by decide]
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : Piece.loop.base + 2798476#64 = thirdAt := by decide
  rv_steps 1 linked ex linked [vecAt, first, last, at_, ratio,
    elements out (show count ≤ 100000 by omega)] 248
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

/-- The entry of the jump table loads the two pointers first. -/
theorem separatorStart (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 5188, r, m⟩ (fun t =>
      t.pc = evalEntry + 5192 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 13 = altHi ∧
      t.regs 14 = altLo ∧ t.mem = m) := by
  refine enterSlice storeSlice storeCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, first, last] 4
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩

/-- The handler stores the position after the opcode and the index of the
opcode. -/
theorem separatorStore (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 2048)
    (cursor : readLE m (sp + 208#64) 8 = cur) (execAt : readLE m (sp + 80#64) 8 = exec)
    (index : r 23 = word i) (write : DataAccess p.writable (exec + 36#64) 4)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 5192, r, m⟩ (fun t =>
      t.pc = evalEntry + 484 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 25 = r 13 ∧
      t.regs 26 = r 14 ∧ t.regs 12 = word count ∧ t.regs 20 = third ∧
      t.mem = storeLE 4 (storeLE 8 m (sp + 48#64) cur) (exec + 36#64) (word i)) := by
  refine enterSlice storeSlice storeCode 4 linked rfl (by decide) fun code ex => ?_
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : storeSlice.base + 2793524#64 = thirdAt := by decide
  rv_steps 3 code ex room [top, vecAt, first, last, cursor, execAt, index, at_, ratio,
    elements out (show count ≤ 100000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
