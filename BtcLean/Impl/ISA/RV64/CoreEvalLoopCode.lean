import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.EvalLimit

/-!
  # The end of the loop on RV64

  After every opcode the loop compares the number of elements on both
  stacks with 1000, counts the position of the opcode and compares the
  cursor with the end of the script.

  Checked claims:
  * `sizeOver`, `sizeFits`: the two outcomes of the size check. Before the
    end of the script the loop starts again.
  * `scriptDone`: at the end the status becomes zero and the function goes to
    its exit with a true result.
  * `scriptOpen`: an open conditional at the end is an error.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp err cur stop altHi altLo vec out : Word}
  {r : Nat → Word} {count i j : Nat}

/-- The number of elements from both ends of their headers. -/
theorem elements (a : Word) (small : count ≤ 10000000) :
    (a + (word (24 * count) + -a)).sshiftRight 3 * third = word count := by
  have := Eval.count a (n := count) (by omega)
  rwa [BitVec.sub_eq_add_neg, BitVec.add_assoc] at this

/-- The number of elements of the main stack is computed. -/
theorem countStack (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 460, r, m⟩ (fun t =>
      t.pc = evalEntry + 484 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 25 = altHi ∧
      t.regs 26 = altLo ∧ t.regs 12 = word count ∧ t.regs 20 = third ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 460 = Piece.loop.base + 224 by decide]
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : Piece.loop.base + 2798476#64 = thirdAt := by decide
  rv_steps 1 linked ex room [top, vecAt, first, last, alt, altEnd, at_, ratio,
    elements out (show count ≤ 10000000 by omega)] 248
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

/-- More than 1000 elements on both stacks end the loop. -/
theorem sizeOver (linked : Linked p m) (r25 : r 25 = altHi) (high : altHi = altLo + word (24 * j))
    (r26 : r 26 = altLo) (counted : r 12 = word count) (ratio : r 20 = third)
    (many : 1000 < count + j) (small : count ≤ 8000512) (small' : j ≤ 8000512) (errAt : r 19 = err)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 484, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 7)) := by
  have whole := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 484 = Piece.loop.base + 248 by decide]
  have null : (err == 0#64) = false := by simpa using some
  rw [high] at r25
  rv_steps 2 linked ex linked [r25, r26, counted, ratio,
    elements altLo (show j ≤ 10000000 by omega), X86.Counts.add,
    X86.Counts.value (n := j + count) (by omega), show ¬j + count ≤ 1000 by omega]
  refine enterPiece .sizes 24 whole (by decide) fun code2 ex2 => ?_
  simp only [Piece.image] at code2 ex2
  rv_steps 2 code2 ex2 linked [errAt, null]
  refine enterPiece .loop 296 whole (by decide) fun code3 ex3 => ?_
  simp only [Piece.image] at code3 ex3
  rv_steps 2 code3 ex3 linked [errAt] 302
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], r25.trans high.symm, r26, rfl, rfl⟩

/-- At most 1000 elements are allowed. The loop then counts the position and
looks for more bytes. -/
theorem sizeFits (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (r25 : r 25 = altLo + word (24 * j)) (r26 : r 26 = altLo)
    (counted : r 12 = word count) (ratio : r 20 = third) (few : count + j ≤ 1000)
    (index : r 23 = word i) (small : i < 2 ^ 24)
    (cursor : readLE m (sp + 208#64) 8 = cur) (end_ : r 27 = stop) :
    CheckedArrives p ⟨evalEntry + 484, r, m⟩ (fun t =>
      t.pc = (if cur.toNat < stop.toNat then evalEntry + 372 else evalEntry + 516) ∧
      (∀ j ∈ evalKept, j ≠ 23 → t.regs j = r j) ∧ t.regs 23 = word (i + 1) ∧
      t.regs 25 = altLo + word (24 * j) ∧ t.regs 26 = altLo ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 484 = Piece.loop.base + 248 by decide]
  by_cases before : cur.toNat < stop.toNat <;>
  · rv_steps 2 linked ex room [top, r25, r26, counted, ratio,
      elements altLo (show j ≤ 10000000 by omega), X86.Counts.add,
      X86.Counts.value (n := j + count) (by omega), show j + count ≤ 1000 by omega, index,
      X86.Counts.signed (n := i + 1) (by omega), cursor, end_, before]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, r25, r26, rfl⟩

/-- At the end of the script no conditional may be open. The status becomes
zero and the function goes to its exit with a true result. -/
theorem scriptDone (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (closed : readLE m (sp + 96#64) 8 = 0) (errAt : r 19 = err)
    (first : readLE m (sp + 336#64) 8 = altLo) (last : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 516, r, m⟩ (fun t =>
      t.pc = evalEntry + 538 ∧ (∀ j ∈ [2, 3, 4], t.regs j = r j) ∧ t.regs 25 = altHi ∧
      t.regs 26 = altLo ∧ t.regs 8 = 1 ∧ t.mem = storeLE 4 m err 0) := by
  have whole := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 516 = Piece.loop.base + 280 by decide]
  have null : (err == 0#64) = false := by simpa using some
  rv_steps 2 linked ex room [top, closed, bne, beq_self_eq_true]
  refine enterPiece .mid 742 whole (by decide) fun code2 ex2 => ?_
  simp only [Piece.image] at code2 ex2
  rv_steps 2 code2 ex2 room [errAt, null]
  refine enterPiece .loop 890 whole (by decide) fun code3 ex3 => ?_
  simp only [Piece.image] at code3 ex3
  rv_steps 2 code3 ex3 room [top, errAt, first, last]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- An open conditional at the end of the script is an error. -/
theorem scriptOpen (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (r25 : r 25 = altHi) (r26 : r 26 = altLo)
    (depth : readLE m (sp + 96#64) 8 = word count) (deep : 0 < count) (small : count ≤ 4000000)
    (errAt : r 19 = err) (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 516, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 19)) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 516 = Piece.loop.base + 280 by decide]
  have null : (err == 0#64) = false := by simpa using some
  have open_ : (word count == 0#64) = false := by
    rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  rv_steps 4 linked ex room [top, depth, open_, errAt, null, bne] 302
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], r25, r26, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
