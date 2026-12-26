import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.CoreEvalHelpers
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice
import BtcLean.Impl.ISA.RV64.CoreTimelock

/-!
  # The steps of the two timelock opcodes on RV64

  OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY have separate handlers
  of the same form. The top element is read as a number and passed to a
  method of the signature checker.

  Checked claims:
  * Without its flag an opcode does nothing.
  * The calls get the top element, the limit of five bytes and the checker.
  * An operand with bit 31 makes OP_CHECKSEQUENCEVERIFY do nothing.
  * The status is 17 for an empty stack, 20 for a negative operand and 21
    for an operand that the transaction does not satisfy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def lockRaw := isa_region coreRV64EvalScript 4018 92
private def sequenceRaw := isa_region coreRV64EvalScript 3338 100
private def skipRaw := isa_region coreRV64EvalScript 5624 22
private def lockEmptyRaw := isa_region coreRV64EvalScript 15042 20
private def sequenceEmptyRaw := isa_region coreRV64EvalScript 14990 20
private def lockNegativeRaw := isa_region coreRV64EvalScript 15062 26
private def sequenceNegativeRaw := isa_region coreRV64EvalScript 14944 26

private def lockCode := lockRaw.val
private def sequenceCode := sequenceRaw.val
private def skipCode := skipRaw.val
private def lockEmptyCode := lockEmptyRaw.val
private def sequenceEmptyCode := sequenceEmptyRaw.val
private def lockNegativeCode := lockNegativeRaw.val
private def sequenceNegativeCode := sequenceNegativeRaw.val

private def lockSlice : Slice := ⟨4018, lockCode, by decide +kernel, _, by decide +kernel,
  lockRaw.property⟩
private def sequenceSlice : Slice := ⟨3338, sequenceCode, by decide +kernel, _,
  by decide +kernel, sequenceRaw.property⟩
private def skipSlice : Slice := ⟨5624, skipCode, by decide +kernel, _, by decide +kernel,
  skipRaw.property⟩
private def lockEmptySlice : Slice := ⟨15042, lockEmptyCode, by decide +kernel, _,
  by decide +kernel, lockEmptyRaw.property⟩
private def sequenceEmptySlice : Slice := ⟨14990, sequenceEmptyCode, by decide +kernel, _,
  by decide +kernel, sequenceEmptyRaw.property⟩
private def lockNegativeSlice : Slice := ⟨15062, lockNegativeCode, by decide +kernel, _,
  by decide +kernel, lockNegativeRaw.property⟩
private def sequenceNegativeSlice : Slice := ⟨14944, sequenceNegativeCode, by decide +kernel, _,
  by decide +kernel, sequenceNegativeRaw.property⟩

namespace Timelock

/-- The start of the handler. -/
def entry : Timelock → Nat
  | lockTime => 4018
  | sequence => 3338

/-- The slot of the frame that holds the number. -/
def slot : Timelock → Word
  | lockTime => 216#64
  | sequence => 224#64

/-- The verification flag. -/
def mask : Timelock → Word
  | lockTime => 512#64
  | sequence => 1024#64

/-- The place in the method table of the checker. -/
def place : Timelock → Word
  | lockTime => 16#64
  | sequence => 24#64

/-- The return address of the call that reads the number. -/
def read : Timelock → Nat
  | lockTime => 4066
  | sequence => 3386

/-- The return address of the call of the method. -/
def answered : Timelock → Nat
  | lockTime => 4086
  | sequence => 3414

/-- The flags contain the flag of the opcode. -/
def enabled (c : Timelock) (flags : Word) : Bool := !(flags &&& c.mask == 0#64)

/-- The operand switches the check off: bit 31 for OP_CHECKSEQUENCEVERIFY. -/
def ignored : Timelock → Int → Bool
  | lockTime, _ => false
  | sequence, v => v.toNat.testBit 31

end Timelock

private theorem top_bit_word (x : Word) :
    (BitVec.signExtend 64 (BitVec.truncate 32 x >>> 31) == 0#64) = !x.getLsbD 31 := by
  bv_decide

/-- The code tests bit 31 of the operand. -/
private theorem top_bit {v : Int} (nonneg : ¬v < 0) (signed : (BitVec.ofInt 64 v).toInt = v) :
    (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofInt 64 v) >>> 31) == 0#64) =
      !v.toNat.testBit 31 := by
  have value : (BitVec.ofInt 64 v).toNat = v.toNat := by
    have := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 v)
    have := (BitVec.ofInt 64 v).isLt
    split at * <;> omega
  rw [← value, ← BitVec.getLsbD]
  exact top_bit_word _

/-- The top header is 24 bytes below the end. -/
private theorem previous (out : Word) (n : Nat) :
    out + (word (24 * (n + 1)) + 18446744073709551592#64) = out + word (24 * n) := by
  rw [show word (24 * (n + 1)) = word (24 * n) + 24#64 from BitVec.ofNat_add .., BitVec.add_assoc,
    show (24#64 + 18446744073709551592#64 : Word) = 0#64 by decide, BitVec.add_zero]

variable {p : Permissions} {m : Memory} {E : EvalCall} {out table : Word} {r : Nat → Word}
  {count : Nat} {v : Int} {bit : Bool} {c : Timelock}

/-- Without its flag the opcode does nothing. -/
theorem timelockSkip (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (cells : Cells m E.sp E.cells) (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out)
    (last : readLE m (E.vec + 8#64) 8 = out + word (24 * count))
    (small : count ≤ 8000512) (off : c.enabled E.flags = false)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.entry, r, m⟩ (fun t =>
      EvalSite E (evalEntry + 484) t ∧ t.regs 25 = E.altLast ∧ t.regs 26 = E.altFirst ∧
      t.regs 20 = third ∧ t.regs 12 = word count ∧ t.mem = m) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have whole := linked
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE m (E.sp + o) i = w := cells _ mem
  have c56 := cell 56#64 8 E.flags (by simp [EvalCall.cells])
  have alt := cell 336#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cell 344#64 8 E.altLast (by simp [EvalCall.cells])
  have at_ : skipSlice.base + 2793088#64 = thirdAt := by decide
  rw [Timelock.enabled, Bool.not_eq_false'] at off
  cases c
  · refine enterSlice lockSlice lockCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at off
    rv_steps 1 code ex room [r2, r9, c56, first, last, off, ↓reduceIte]
    refine enterSlice skipSlice skipCode 0 whole rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [r2, alt, altEnd, at_, ratio,
      elements out (show count ≤ 10000000 by omega)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl, rfl,
      rfl, rfl, rfl⟩
  · refine enterSlice sequenceSlice sequenceCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at off
    rv_steps 1 code ex room [r2, r9, c56, first, last, off, ↓reduceIte]
    refine enterSlice skipSlice skipCode 0 whole rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [r2, alt, altEnd, at_, ratio,
      elements out (show count ≤ 10000000 by omega)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl, rfl,
      rfl, rfl, rfl⟩

/-- An empty stack is an error. -/
theorem timelockNothing (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (cells : Cells m E.sp E.cells) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) (first : readLE m E.vec 8 = out)
    (last : readLE m (E.vec + 8#64) 8 = out) (on : c.enabled E.flags = true) (some : E.err ≠ 0)
    (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.entry, r, m⟩
      (FailedAt r E.altLast E.altFirst (storeLE 4 m E.err 17)) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have whole := linked
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have null : (E.err == 0#64) = false := by simpa using some
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE m (E.sp + o) i = w := cells _ mem
  have c56 := cell 56#64 8 E.flags (by simp [EvalCall.cells])
  have alt := cell 336#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cell 344#64 8 E.altLast (by simp [EvalCall.cells])
  rw [Timelock.enabled, Bool.not_eq_true'] at on
  cases c
  · refine enterSlice lockSlice lockCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at on
    rv_steps 3 code ex room [r2, r9, c56, first, last, on, beq_self_eq_true, bne]
    refine enterSlice lockEmptySlice lockEmptyCode 0 whole rfl (by decide) fun code ex => ?_
    rv_steps 3 code ex room [r2, r19, alt, altEnd, null]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩
  · refine enterSlice sequenceSlice sequenceCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at on
    rv_steps 3 code ex room [r2, r9, c56, first, last, on, beq_self_eq_true, bne]
    refine enterSlice sequenceEmptySlice sequenceEmptyCode 0 whole rfl (by decide) fun code ex => ?_
    rv_steps 3 code ex room [r2, r19, alt, altEnd, null]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- The top element is passed to the constructor of CScriptNum. -/
theorem timelockNumber (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (cells : Cells m E.sp E.cells) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) (first : readLE m E.vec 8 = out)
    (last : readLE m (E.vec + 8#64) 8 = out + word (24 * (count + 1))) (small : count ≤ 8000512)
    (on : c.enabled E.flags = true) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.entry, r, m⟩ (fun t =>
      t.pc = coreRV64ReadNumberBase ∧ t.mem = m ∧
      t.regs 1 = evalEntry + BitVec.ofNat 64 c.read ∧ EvalHold E t.regs ∧
      Regs [(8, E.sp + c.slot)] t.regs ∧ t.regs 10 = E.sp + c.slot ∧
      t.regs 11 = out + word (24 * count) ∧ t.regs 12 = 0 ∧ t.regs 13 = word 5) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE m (E.sp + o) i = w := cells _ mem
  have c56 := cell 56#64 8 E.flags (by simp [EvalCall.cells])
  have c104 := cell 104#64 8 0 (by simp [EvalCall.cells])
  rw [Timelock.enabled, Bool.not_eq_true'] at on
  have differ : (out + word (24 * (count + 1)) == out) = false :=
    X86.Counts.differ out (by omega) (by omega)
  have some : (word (24 * (count + 1)) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [X86.Counts.value (by omega)] at this
    simp at this
  cases c
  · refine enterSlice lockSlice lockCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at on
    rv_steps 4 code ex room [r2, r9, c56, c104, first, last, on, differ, some, bne,
      X86.Counts.distance]
    exact ⟨_, .refl, by dsimp only; decide, rfl, by dsimp only [Timelock.read]; rfl,
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, Timelock.slot], rfl,
      previous out count, rfl, rfl⟩
  · refine enterSlice sequenceSlice sequenceCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at on
    rv_steps 4 code ex room [r2, r9, c56, c104, first, last, on, differ, some, bne,
      X86.Counts.distance]
    exact ⟨_, .refl, by dsimp only; decide, rfl, by dsimp only [Timelock.read]; rfl,
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, Timelock.slot], rfl,
      previous out count, rfl, rfl⟩

/-- The method of the checker gets the number. A negative number is an
error. -/
theorem timelockMethod (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (cells : Cells m E.sp E.cells) (r8 : r 8 = E.sp + c.slot)
    (number : readLE m (E.sp + c.slot) 8 = BitVec.ofInt 64 v)
    (signed : (BitVec.ofInt 64 v).toInt = v) (readChecker : DataAccess p.readable E.checker 8)
    (tableAt : readLE m E.checker 8 = table)
    (readTable : DataAccess p.readable (table + c.place) 8)
    (methodAt : readLE m (table + c.place) 8 = c.base) (some : E.err ≠ 0)
    (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.read, r, m⟩ (fun t =>
      if v < 0 then FailedAt r E.altLast E.altFirst (storeLE 4 m E.err 20) t
      else if c.ignored v then EvalSite E (evalEntry + 460) t ∧ t.mem = m
      else Calling E.sp t.regs m c.base (evalEntry + BitVec.ofNat 64 c.answered) t ∧
        EvalHold E t.regs ∧ t.regs 10 = E.checker ∧ t.regs 11 = E.sp + c.slot) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have whole := linked
  have null : (E.err == 0#64) = false := by simpa using some
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE m (E.sp + o) i = w := cells _ mem
  have c88 := cell 88#64 8 E.checker (by simp [EvalCall.cells])
  have alt := cell 336#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cell 344#64 8 E.altLast (by simp [EvalCall.cells])
  have sign : decide ((0#64 : Word).toInt ≤ (BitVec.ofInt 64 v).toInt) = !decide (v < 0) := by
    rw [signed, ← decide_not, decide_eq_decide]
    exact not_lt.symm
  cases c
  · refine enterSlice lockSlice lockCode 48 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.slot, Timelock.place, Timelock.base] at *
    by_cases neg : v < 0
    · simp only [neg, ↓reduceIte]
      rv_steps 2 code ex room [r2, r8, number, sign, neg, decide_true, Bool.not_true]
      refine enterSlice lockNegativeSlice lockNegativeCode 0 whole rfl (by decide) fun code ex => ?_
      rv_steps 3 code ex room [r2, r19, alt, altEnd, null, bne]
      exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩
    · simp only [neg, ↓reduceIte, Timelock.ignored, Bool.false_eq_true]
      rv_steps 2 code ex room [r2, r8, number, sign, neg, c88, tableAt, methodAt, decide_false,
        Bool.not_false]
      exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
        hold.keep (by simp [evalKept, put_apply]), rfl, rfl⟩
  · refine enterSlice sequenceSlice sequenceCode 48 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.slot, Timelock.place, Timelock.base] at *
    by_cases neg : v < 0
    · simp only [neg, ↓reduceIte]
      rv_steps 2 code ex room [r2, r8, number, sign, neg, decide_true, Bool.not_true]
      refine enterSlice sequenceNegativeSlice sequenceNegativeCode 0 whole rfl (by decide)
        fun code ex => ?_
      rv_steps 3 code ex room [r2, r19, alt, altEnd, null, bne]
      exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩
    · simp only [neg, ↓reduceIte, Timelock.ignored]
      have bit := top_bit neg signed
      by_cases ign : v.toNat.testBit 31 = true
      · simp only [ign, ↓reduceIte, Bool.not_true] at bit ⊢
        rv_steps 2 code ex room [r2, r8, number, sign, neg, bit, bne, decide_false,
          Bool.not_false]
        exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl⟩
      · simp only [ign, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at bit ⊢
        rv_steps 3 code ex room [r2, r8, number, sign, neg, bit, bne, c88, tableAt, methodAt,
          decide_false, Bool.not_false]
        exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
          hold.keep (by simp [evalKept, put_apply]), rfl, rfl⟩

/-- The code tests the answer of the method. -/
theorem timelockEnd (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (cells : Cells m E.sp E.cells)
    (answer : r 10 = if bit then 1#64 else 0#64) (some : E.err ≠ 0)
    (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.answered, r, m⟩ (fun t =>
      if bit then EvalSite E (evalEntry + 460) t ∧ t.mem = m
      else FailedAt r E.altLast E.altFirst (storeLE 4 m E.err 21) t) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have null : (E.err == 0#64) = false := by simpa using some
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE m (E.sp + o) i = w := cells _ mem
  have alt := cell 336#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cell 344#64 8 E.altLast (by simp [EvalCall.cells])
  cases c
  · refine enterSlice lockSlice lockCode 68 linked rfl (by decide) fun code ex => ?_
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
      rv_steps 4 code ex room [r2, r19, answer, alt, altEnd, null, bne, beq_self_eq_true]
      exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩
    · simp only [↓reduceIte] at answer ⊢
      have one : ((1#64 : Word) == 0#64) = false := by decide
      rv_steps 1 code ex room [r2, answer, one, bne]
      exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl⟩
  · refine enterSlice sequenceSlice sequenceCode 76 linked rfl (by decide) fun code ex => ?_
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
      rv_steps 4 code ex room [r2, r19, answer, alt, altEnd, null, bne, beq_self_eq_true]
      exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩
    · simp only [↓reduceIte] at answer ⊢
      have one : ((1#64 : Word) == 0#64) = false := by decide
      rv_steps 1 code ex room [r2, answer, one, bne]
      exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
