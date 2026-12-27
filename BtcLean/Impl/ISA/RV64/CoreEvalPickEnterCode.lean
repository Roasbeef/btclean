import BtcLean.Impl.ISA.RV64.CoreEvalHelperNumberCall
import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps
import BtcLean.Impl.ISA.RV64.CoreEvalPopped
import BtcLean.Impl.ISA.RV64.CoreEvalReach

/-!
  # The operand of OP_PICK and OP_ROLL on RV64

  Both opcodes share one handler. It reads the top element as a number and
  removes it.

  Checked claims:
  * `pickFew`: with fewer than two elements the handler fails.
  * `pickEnter`: otherwise it calls the function that reads the number.
  * `pickPop`: after the call X26 has the number, and the operand is removed.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def enterRaw := isa_region coreRV64EvalScript 2350 154
private def failRaw := isa_region coreRV64EvalScript 14506 22

private def enterCode := enterRaw.val
private def failCode := failRaw.val

private def enterSlice_ : Slice := ⟨2350, enterCode, by decide +kernel, _, by decide +kernel,
  enterRaw.property⟩
private def failSlice : Slice := ⟨14506, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩

/-- OP_PICK and OP_ROLL find fewer than two elements. -/
theorem pickFew : FewCode 2350 1 := by
  rv_few_code 1 enterSlice_ enterCode failSlice failCode 2796362

variable {p : Permissions} {m : Memory} {E : EvalCall} {out head a : Word} {r : Nat → Word}
  {count cap c : Nat} {v : Int}

/-- With two elements the top one is read as a number. -/
theorem pickEnter (b : Body p m E out (count + 2) cap) (hold : EvalHold E r)
    (minimal : readLE m (E.sp + 104#64) 8 = 0) :
    CheckedArrives p ⟨evalEntry + 2350#64, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      t.pc = coreRV64ReadNumberBase ∧ t.regs 1 = evalEntry + 2380#64 ∧
      t.regs 10 = E.sp + 232#64 ∧ t.regs 11 = out + word (24 * (count + 1)) ∧ t.regs 12 = 0 ∧
      t.regs 13 = word 4 := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := b.room
  have first := b.first
  have last := b.last
  have fits := b.fits
  have small := b.small
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have test := manyBytes (count := count + 2) (k := 1) (by omega) (by omega)
  have place : word (24 * (count + 2)) + 18446744073709551592#64 = word (24 * (count + 1)) := by
    rw [show 24 * (count + 2) = 24 * (count + 1) + 24 by omega, ← X86.Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  simp only [Nat.reduceMul, BitVec.reduceToNat] at test
  refine enterSlice enterSlice_ enterCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, X86.Counts.span, X86.Counts.distance, test, minimal,
    place]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide, rfl,
    by simp [put_apply], by simp [put_apply], by simp [put_apply], by simp [put_apply, word]⟩

/-- The signed value of a small number. -/
theorem pickIndex_int (small : v.natAbs < 2 ^ 31) : (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The conversion to 32 bits does not change it. -/
theorem pickIndex_low (small : v.natAbs < 2 ^ 31) :
    ((BitVec.ofInt 64 v).truncate 32).signExtend 64 = BitVec.ofInt 64 v := by
  refine BitVec.eq_of_toInt_eq ?_
  rw [pickIndex_int small, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.truncate_eq_setWidth, BitVec.toInt_setWidth, BitVec.toNat_ofInt]
  simp only [Int.bmod]
  omega

/-- The number is moved to X26 and the operand is removed. -/
theorem pickPop (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (read : Span p.readable E.vec 24) (write : Span p.writable E.vec 24)
    (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (few : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (E.vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c)
    (value : readLE m (E.sp + 232#64) 8 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 31) :
    CheckedArrives p ⟨evalEntry + 2380#64, r, m⟩ fun t =>
      t.mem = storeLE 8 m (E.vec + 8#64) head ∧ EvalHold E t.regs ∧
      Regs [(26, BitVec.ofInt 64 v)] t.regs ∧
      if a = 0 then t.pc = evalEntry + 2444#64
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 2444#64 ∧ t.regs 10 = a ∧
        t.regs 11 = word c := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (E.vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  have some : (out == head + 24#64) = false := BEq.comm.trans (end_differs at_ few).1
  have high : ((2147483647#64).toInt < (BitVec.ofInt 64 v).toInt) = False := by
    rw [pickIndex_int small]
    exact eq_false (by
      rw [show (2147483647#64).toInt = 2147483647 by decide]
      omega)
  have low : ((18446744071562067968#64).toInt ≤ (BitVec.ofInt 64 v).toInt) = True := by
    rw [pickIndex_int small]
    exact eq_true (by
      rw [show (18446744071562067968#64).toInt = -2147483648 by decide]
      omega)
  have flip : 18446744071562067968#64 ^^^ 18446744073709551615#64 = 2147483647#64 := by decide
  refine enterSlice enterSlice_ enterCode 30 linked rfl (by decide) fun code ex => ?_
  rv_steps 4 code ex room [r2, r9, value, flip, high, low, pickIndex_low small, first, last, some,
    bne, begin_]
  by_cases none : a = 0#64
  · subst none
    rv_steps 1 code ex linked [beq_self_eq_true]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply],
      ?_⟩
    dsimp only
    decide
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 2 code ex linked [full, gap, stop_, X86.Counts.distance]
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply],
      ?_⟩
    rw [ite_eq_right none]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
