import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of OP_ELSE on x86-64

  The handler changes only the position of the first false conditional.

  Checked claims:
  * With an open conditional the stored position changes as
    `ConditionStack.toggleTop` does.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ConditionStack)

set_option maxRecDepth 65536

private def elseRaw := isa_region coreAMD64EvalScript 7294 105
private def toggleRaw := isa_region coreAMD64EvalScript 8426 11

private def elseCode := elseRaw.val
private def toggleCode := toggleRaw.val

private def elseSlice : Slice := ⟨7294, elseCode, _, by decide +kernel, elseRaw.property⟩
private def toggleSlice : Slice := ⟨8426, toggleCode, _, by decide +kernel, toggleRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp altHi altLo vec out : Word}
  {r : Nat → Word} {f : Flags} {count n : Nat} {c : ConditionStack}

/-- OP_ELSE with an open conditional. -/
theorem elseOpen (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (depth : readLE m (sp + 96#64) 4 = word c.size) (size : c.size = n + 1) (few : n ≤ 4000000)
    (closed : readLE m (sp + 112#64) 4 = closedWord c)
    (inside : ∀ k, c.firstFalse = some k → k ≤ n) :
    CheckedArrives p ⟨evalEntry + 7294, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = storeLE 4 m (sp + 112#64) (closedWord c.toggleTop)) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  rw [size] at depth
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (word (n + 1))) = word (n + 1) :=
    Counts.low (by omega)
  have deep := count_succ_ne (n := n) (by omega)
  have less := count_pred (n := n) (by omega)
  have headers := headerCount (out := out) small
  refine enterSlice elseSlice elseCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, alt, altEnd, depth, low, deep, Bool.false_eq_true,
    ↓reduceIte]
  cases state : c.firstFalse with
  | none =>
    have now : closedWord c = 4294967295#64 := by rw [closedWord, state]; rfl
    have after : closedWord c.toggleTop = word n := by
      rw [closedWord, ConditionStack.toggleTop, state]
      simp [size]
    rw [now] at closed
    x86_steps 1 code ex room [top, frame, vecAt, first, last, depth, closed, low, less, noneLow,
      noneSame, headers, beq_self_eq_true, ↓reduceIte]
    refine enterSlice toggleSlice toggleCode 0 whole rfl (by decide) fun code ex => ?_
    x86_steps 2 code ex room [top, frame]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, by rw [after]⟩
  | some k =>
    have now : closedWord c = word k := by rw [closedWord, state]; rfl
    have le := inside k state
    have lowK : BitVec.zeroExtend 64 (BitVec.truncate 32 (word k)) = word k :=
      Counts.low (by omega)
    have lowN : BitVec.zeroExtend 64 (BitVec.truncate 32 (word n)) = word n :=
      Counts.low (by omega)
    have other := closed_ne_none (n := k) (by omega)
    have test : (word k == word n) = decide (k = n) := Counts.same (by omega) (by omega)
    rw [now] at closed
    x86_steps 1 code ex room [top, frame, vecAt, first, last, depth, closed, low, lowK, less,
      noneLow, noneSame, headers, other, Bool.false_eq_true, ↓reduceIte]
    by_cases same : k = n
    · have after : closedWord c.toggleTop = 4294967295#64 := by
        rw [closedWord, ConditionStack.toggleTop, state]
        simp [size, same]
      simp only [same, decide_true] at test
      x86_steps 2 code ex room [top, frame, lowK, lowN, same, test, noneSame, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, rfl, by rw [after]⟩
    · have after : closedWord c.toggleTop = word k := by
        rw [closedWord, ConditionStack.toggleTop, state]
        simp [size, same, state]
      simp only [same, decide_false] at test
      x86_steps 2 code ex room [top, frame, lowK, lowN, test, noneSame, Bool.not_false,
        ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, rfl, by rw [after]⟩

end BtcLean.Impl.ISA.X86.Interpreter
