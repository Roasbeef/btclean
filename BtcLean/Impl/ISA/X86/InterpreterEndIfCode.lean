import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_ENDIF on x86-64

  The handler lowers the number of open conditionals and forgets the
  position of the first false one when it was the last.

  Checked claims:
  * With an open conditional the two stored numbers change as
    `ConditionStack.popBack` does.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ConditionStack)

set_option maxRecDepth 65536

private def endRaw := isa_region coreAMD64EvalScript 7103 100

private def endCode := endRaw.val

private def endSlice : Slice := ⟨7103, endCode, _, by decide +kernel, endRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp altHi altLo vec out : Word}
  {r : Nat → Word} {f : Flags} {count n : Nat} {c : ConditionStack}

/-- OP_ENDIF with an open conditional. -/
theorem endOpen (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (away : ∀ o ∈ [(0 : Nat), 8], ∀ w,
      readLE (storeLE 4 m (sp + 96#64) w) (vec + BitVec.ofNat 64 o) 8 =
        readLE m (vec + BitVec.ofNat 64 o) 8)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (depth : readLE m (sp + 96#64) 4 = word c.size) (size : c.size = n + 1) (few : n ≤ 4000000)
    (closed : readLE m (sp + 112#64) 4 = closedWord c)
    (inside : ∀ k, c.firstFalse = some k → k ≤ n) :
    CheckedArrives p ⟨evalEntry + 7103, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = storeLE 4 (storeLE 4 m (sp + 96#64) (word c.popBack.size)) (sp + 112#64)
        (closedWord c.popBack)) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have first' (w : Word) : readLE (storeLE 4 m (sp + 96#64) w) vec 8 = out :=
    (by simpa using away 0 (by decide) w :
      readLE (storeLE 4 m (sp + 96#64) w) vec 8 = readLE m vec 8).trans first
  have last' (w : Word) : readLE (storeLE 4 m (sp + 96#64) w) (vec + 8#64) 8 =
      out + word (24 * count) := (away 8 (by decide) w).trans last
  rw [size] at depth
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (word (n + 1))) = word (n + 1) :=
    Counts.low (by omega)
  have lowN : BitVec.zeroExtend 64 (BitVec.truncate 32 (word n)) = word n :=
    Counts.low (by omega)
  have deep := count_succ_ne (n := n) (by omega)
  have less := count_pred (n := n) (by omega)
  have headers := headerCount (out := out) small
  have popped : c.popBack.size = n := by simp [ConditionStack.popBack, size]
  rw [popped]
  refine enterSlice endSlice endCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, alt, altEnd, depth, low, deep, Bool.false_eq_true,
    ↓reduceIte]
  x86_steps 1 code ex room [top, frame, vecAt, closed, depth, low, less]
  have slot := room.store 96#64 4 (by decide)
  refine ⟨⟨room.load _ 4 (by decide), slot⟩, (store_next code ex slot fun code => ?_).2⟩
  rw [show word (n + 1) + 18446744073709551615#64 = word n by
    rw [show word (n + 1) = word n + 1#64 from (Counts.add n 1).symm, BitVec.add_assoc]
    exact BitVec.add_zero _] at code ⊢
  cases state : c.firstFalse with
  | none =>
    have now : closedWord c = 4294967295#64 := by rw [closedWord, state]; rfl
    have after : closedWord c.popBack = 4294967295#64 := by
      rw [closedWord, ConditionStack.popBack, state]
      rfl
    rw [now]
    x86_steps 1 code ex room [top, frame, vecAt, first', last', headers, low, lowN, noneSame,
      ite_self]
    x86_steps 1 code ex room [top, frame]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
      rfl, rfl, by rw [after]⟩
  | some k =>
    have now : closedWord c = word k := by rw [closedWord, state]; rfl
    have le := inside k state
    have lowK : BitVec.zeroExtend 64 (BitVec.truncate 32 (word k)) = word k :=
      Counts.low (by omega)
    have test : (word n == word k) = decide (n = k) := Counts.same (by omega) (by omega)
    rw [now]
    x86_steps 1 code ex room [top, frame, vecAt, first', last', headers, low, lowN, lowK, noneSame,
      test]
    by_cases same : n = k
    · have after : closedWord c.popBack = 4294967295#64 := by
        rw [closedWord, ConditionStack.popBack, state]
        simp [size, same]
      simp only [same, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, noneSame]
        at code ⊢
      x86_steps 1 code ex room [top, frame]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, rfl, by rw [after]⟩
    · have after : closedWord c.popBack = word k := by
        rw [closedWord, ConditionStack.popBack, state]
        have other : ¬k = n := fun h => same h.symm
        simp [size, other]
      simp only [same, decide_false, Bool.not_false, ↓reduceIte, lowK] at code ⊢
      x86_steps 1 code ex room [top, frame]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, rfl, by rw [after]⟩

end BtcLean.Impl.ISA.X86.Interpreter
