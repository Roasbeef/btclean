import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The steps of the two timelock opcodes on x86-64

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

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def lockRaw := isa_region coreAMD64EvalScript 6286 175
private def sequenceRaw := isa_region coreAMD64EvalScript 6464 188
private def skipRaw := isa_region coreAMD64EvalScript 8043 37
private def lockEmptyRaw := isa_region coreAMD64EvalScript 11822 40
private def sequenceEmptyRaw := isa_region coreAMD64EvalScript 11752 40
private def lockNegativeRaw := isa_region coreAMD64EvalScript 20817 45
private def sequenceNegativeRaw := isa_region coreAMD64EvalScript 11689 45

private def lockCode := lockRaw.val
private def sequenceCode := sequenceRaw.val
private def skipCode := skipRaw.val
private def lockEmptyCode := lockEmptyRaw.val
private def sequenceEmptyCode := sequenceEmptyRaw.val
private def lockNegativeCode := lockNegativeRaw.val
private def sequenceNegativeCode := sequenceNegativeRaw.val

private def lockPart : Slice := ⟨6286, lockCode, _, by decide +kernel, lockRaw.property⟩
private def sequencePart : Slice :=
  ⟨6464, sequenceCode, _, by decide +kernel, sequenceRaw.property⟩
private def skipPart : Slice := ⟨8043, skipCode, _, by decide +kernel, skipRaw.property⟩
private def lockEmptyPart : Slice :=
  ⟨11822, lockEmptyCode, _, by decide +kernel, lockEmptyRaw.property⟩
private def sequenceEmptyPart : Slice :=
  ⟨11752, sequenceEmptyCode, _, by decide +kernel, sequenceEmptyRaw.property⟩
private def lockNegativePart : Slice :=
  ⟨20817, lockNegativeCode, _, by decide +kernel, lockNegativeRaw.property⟩
private def sequenceNegativePart : Slice :=
  ⟨11689, sequenceNegativeCode, _, by decide +kernel, sequenceNegativeRaw.property⟩

/-- The two timelock opcodes. -/
inductive Timelock where
  /-- OP_CHECKLOCKTIMEVERIFY. -/
  | lockTime
  /-- OP_CHECKSEQUENCEVERIFY. -/
  | sequence

namespace Timelock

/-- The start of the handler. -/
def entry : Timelock → Nat
  | lockTime => 6286
  | sequence => 6464

/-- The slot of the frame that holds the number. -/
def slot : Timelock → Word
  | lockTime => 192#64
  | sequence => 200#64

/-- The verification flag. -/
def mask : Timelock → Word
  | lockTime => 512#64
  | sequence => 1024#64

/-- The place in the method table of the checker. -/
def place : Timelock → Word
  | lockTime => 16#64
  | sequence => 24#64

/-- The method of the checker. -/
def method : Timelock → Helper
  | lockTime => .lockTime
  | sequence => .sequence

/-- The return address of the call that reads the number. -/
def read : Timelock → Nat
  | lockTime => 6374
  | sequence => 6552

/-- The return address of the call of the method. -/
def answered : Timelock → Nat
  | lockTime => 6404
  | sequence => 6595

/-- The flags contain the flag of the opcode. -/
def enabled (c : Timelock) (flags : Word) : Bool :=
  !(((flags &&& c.mask).truncate 32).zeroExtend 64 == 0#64)

/-- The operand switches the check off: bit 31 for OP_CHECKSEQUENCEVERIFY. -/
def ignored : Timelock → Int → Bool
  | lockTime, _ => false
  | sequence, v => v.toNat.testBit 31

end Timelock

/-- The loop continues with the next opcode and nothing changed. -/
def PassedAt (fs sp script : Word) (m : Memory) (t : State) : Prop :=
  t.pc = evalEntry + 638 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
  t.regs 12 = script ∧ t.mem = m

/-- The sign extension and the narrowing keep the tested byte. -/
private theorem tested (x : Word) (bit : Bool) (low : x.truncate 8 = if bit then 1#8 else 0#8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8 x))) ==
      0#64) = !bit := by
  rw [low]
  cases bit <;> decide

private theorem top_bit_word (x : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (x &&& 18446744071562067968#64)) == 0#64) =
      !x.getLsbD 31 := by
  bv_decide

/-- The code tests bit 31 of the operand. -/
private theorem top_bit {v : Int} (nonneg : ¬v < 0) (signed : (BitVec.ofInt 64 v).toInt = v) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofInt 64 v &&& 18446744071562067968#64)) ==
      0#64) = !v.toNat.testBit 31 := by
  have value : (BitVec.ofInt 64 v).toNat = v.toNat := by
    have := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 v)
    have := (BitVec.ofInt 64 v).isLt
    split at * <;> omega
  rw [← value, ← BitVec.getLsbD]
  generalize BitVec.ofInt 64 v = x
  exact top_bit_word x

/-- The top header is 24 bytes below the end. -/
private theorem previous (out : Word) (n : Nat) :
    out + (word (24 * (n + 1)) + 18446744073709551592#64) = out + word (24 * n) := by
  rw [show word (24 * (n + 1)) = word (24 * n) + 24#64 from BitVec.ofNat_add .., BitVec.add_assoc,
    show (24#64 + 18446744073709551592#64 : Word) = 0#64 by decide, BitVec.add_zero]

/-- The answer false clears the low byte of R14. -/
private theorem narrow (x : Word) (low : x.truncate 8 = 0#8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 x)).truncate 8 = 0#8 := by
  bv_decide

variable {p : Permissions} {m : Memory} {fs sp vec out err altHi altLo flags checker table : Word}
  {r : Nat → Word} {f : Flags} {count : Nat} {v : Int} {bit : Bool} {c : Timelock}

/-- Without its flag the opcode does nothing. -/
theorem timelockSkip (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (small : count ≤ 8000512) (flagsAt : readLE m (sp + 104#64) 4 = flags)
    (off : c.enabled flags = false)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.entry, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = m) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have headers := headerCount (out := out) small
  rw [Timelock.enabled, Bool.not_eq_false'] at off
  cases c
  · refine enterSlice lockPart lockCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at off
    x86_steps 1 code ex room [frame, vecAt, first, last, flagsAt, off, ↓reduceIte]
    refine enterSlice skipPart skipCode 0 whole rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [frame, alt, altEnd, BitVec.mul_comm, headers]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterSlice sequencePart sequenceCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at off
    x86_steps 1 code ex room [frame, vecAt, first, last, flagsAt, off, ↓reduceIte]
    refine enterSlice skipPart skipCode 0 whole rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [frame, alt, altEnd, BitVec.mul_comm, headers]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
      rfl, rfl⟩

/-- An empty stack is an error. -/
theorem timelockNothing (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out)
    (flagsAt : readLE m (sp + 104#64) 4 = flags) (on : c.enabled flags = true)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.entry, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 17)) := by
  have whole := linked
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  rw [Timelock.enabled, Bool.not_eq_true'] at on
  cases c
  · refine enterSlice lockPart lockCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at on
    x86_steps 2 code ex room [frame, vecAt, first, last, flagsAt, on, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
    refine enterSlice lockEmptyPart lockEmptyCode 0 whole rfl (by decide) fun code ex => ?_
    x86_steps 3 code ex room [frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩
  · refine enterSlice sequencePart sequenceCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at on
    x86_steps 2 code ex room [frame, vecAt, first, last, flagsAt, on, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
    refine enterSlice sequenceEmptyPart sequenceEmptyCode 0 whole rfl (by decide) fun code ex => ?_
    x86_steps 3 code ex room [frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      rfl, rfl⟩

/-- The top element is passed to the constructor of CScriptNum. -/
theorem timelockNumber (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 1)))
    (small : count ≤ 8000512) (flagsAt : readLE m (sp + 104#64) 4 = flags)
    (on : c.enabled flags = true) (minimal : readLE m (sp + 67#64) 1 = 0) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.entry, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put r 3 (sp + c.slot)) m Helper.number.base
        (evalEntry + BitVec.ofNat 64 c.read) t ∧ t.regs 7 = sp + c.slot ∧
      t.regs 6 = out + word (24 * count) ∧ t.regs 2 = 0 ∧ t.regs 1 = word 5) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  rw [Timelock.enabled, Bool.not_eq_true'] at on
  have differ : (out + word (24 * (count + 1)) == out) = false :=
    Counts.differ out (by omega) (by omega)
  have some : (word (24 * (count + 1)) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat eq
    rw [Counts.value (by omega)] at this
    simp at this
  cases c
  · refine enterSlice lockPart lockCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at on
    x86_steps 2 code ex room [top, frame, vecAt, first, last, flagsAt, on, minimal, differ, some,
      Counts.distance, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 code ex room [top, frame, some, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [Helper.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by
        simp [calleeSaved, put_apply, frame, Timelock.slot]⟩,
      rfl, previous out count, by simp only [put_apply]; rw [minimal]; rfl, rfl⟩
  · refine enterSlice sequencePart sequenceCode 0 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.mask] at on
    x86_steps 2 code ex room [top, frame, vecAt, first, last, flagsAt, on, minimal, differ, some,
      Counts.distance, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 code ex room [top, frame, some, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [Helper.base]; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by
        simp [calleeSaved, put_apply, frame, Timelock.slot]⟩,
      rfl, previous out count, by simp only [put_apply]; rw [minimal]; rfl, rfl⟩

/-- The method of the checker gets the number. A negative number is an
error. -/
theorem timelockMethod (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (hold : r 3 = sp + c.slot)
    (number : readLE m (sp + c.slot) 8 = BitVec.ofInt 64 v) (signed : (BitVec.ofInt 64 v).toInt = v)
    (checkerAt : readLE m (sp + 72#64) 8 = checker) (readChecker : UserSpan p.readable checker 8)
    (tableAt : readLE m checker 8 = table) (readTable : UserSpan p.readable (table + c.place) 8)
    (methodAt : readLE m (table + c.place) 8 = c.method.base)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.read, r, f, m, fs⟩ (fun t =>
      if v < 0 then FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 20) t
      else if c.ignored v then PassedAt fs sp (r 12) m t
      else Calling sp fs r m c.method.base (evalEntry + BitVec.ofNat 64 c.answered) t ∧
        t.regs 7 = checker ∧ t.regs 6 = sp + c.slot) := by
  have whole := linked
  have null : (err == 0#64) = false := by simpa using some
  cases c
  · refine enterSlice lockPart lockCode 88 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.slot, Timelock.place, Timelock.method, Helper.base] at *
    by_cases neg : v < 0
    · simp only [neg, ↓reduceIte]
      x86_steps 1 code ex room [top, frame, hold, number, signed, neg, decide_true, ↓reduceIte]
      refine enterSlice lockNegativePart lockNegativeCode 0 whole rfl (by decide) fun code ex => ?_
      x86_steps 3 code ex room [frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, rfl, rfl⟩
    · simp only [neg, ↓reduceIte, Timelock.ignored, Bool.false_eq_true]
      x86_steps 2 code ex room [top, frame, hold, number, signed, neg, checkerAt, tableAt,
        methodAt, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨readTable, room.store 18446744073709551608#64 8 (by decide)⟩, ?_⟩
      exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩
  · refine enterSlice sequencePart sequenceCode 88 linked rfl (by decide) fun code ex => ?_
    simp only [Timelock.slot, Timelock.place, Timelock.method, Helper.base] at *
    by_cases neg : v < 0
    · simp only [neg, ↓reduceIte]
      x86_steps 1 code ex room [top, frame, hold, number, signed, neg, decide_true, ↓reduceIte]
      refine enterSlice sequenceNegativePart sequenceNegativeCode 0 whole rfl (by decide)
        fun code ex => ?_
      x86_steps 3 code ex room [frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, rfl, rfl⟩
    · simp only [neg, ↓reduceIte, Timelock.ignored]
      have bit := top_bit neg signed
      by_cases ign : v.toNat.testBit 31 = true
      · simp only [ign, ↓reduceIte, Bool.not_true] at bit ⊢
        x86_steps 2 code ex room [top, frame, hold, number, signed, neg, bit, decide_false,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl⟩
      · simp only [ign, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at bit ⊢
        x86_steps 3 code ex room [top, frame, hold, number, signed, neg, bit, checkerAt, tableAt,
          methodAt, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨readTable, room.store 18446744073709551608#64 8 (by decide)⟩, ?_⟩
        exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq]; rfl,
          by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The code tests the answer of the method. -/
theorem timelockEnd (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (answer : (r 0).truncate 8 = if bit then 1#8 else 0#8)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 c.answered, r, f, m, fs⟩ (fun t =>
      if bit then PassedAt fs sp (r 12) m t
      else FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 21) t) := by
  have null : (err == 0#64) = false := by simpa using some
  have test := tested _ bit answer
  cases c
  · refine enterSlice lockPart lockCode 118 linked rfl (by decide) fun code ex => ?_
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
      x86_steps 4 code ex room [top, frame, test, errAt, alt, altEnd, null, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, narrow _ answer, rfl⟩
    · simp only [↓reduceIte]
      x86_steps 1 code ex room [top, frame, test, Bool.not_true, Bool.not_false, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl⟩
  · refine enterSlice sequencePart sequenceCode 131 linked rfl (by decide) fun code ex => ?_
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
      x86_steps 4 code ex room [top, frame, test, errAt, alt, altEnd, null, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl,
        rfl, narrow _ answer, rfl⟩
    · simp only [↓reduceIte]
      x86_steps 1 code ex room [top, frame, test, Bool.not_true, Bool.not_false, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
