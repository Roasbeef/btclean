import BtcLean.Impl.ISA.CoreNumberImages
import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterClosedWord
import BtcLean.Impl.ISA.X86.InterpreterHashCode
import BtcLean.Impl.ISA.X86.InterpreterHelpers
import BtcLean.Impl.ISA.X86.InterpreterSite
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The end of the binary arithmetic opcodes on x86-64

  After the push the handler counts the elements. NUMEQUALVERIFY then tests
  the number that it has just pushed.

  Checked claims:
  * The other opcodes go back to the loop with the count.
  * NUMEQUALVERIFY removes the number one again and gives the status 14 for
    the number zero.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def countRaw := isa_region coreAMD64EvalScript 12221 79
private def testRaw := isa_region coreAMD64EvalScript 12623 169

private def countCode := countRaw.val
private def testCode := testRaw.val

private def countPart : Slice := ⟨12221, countCode, _, by decide +kernel, countRaw.property⟩
private def testPart : Slice := ⟨12623, testCode, _, by decide +kernel, testRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out a : Word}
  {r : Nat → Word} {f : Flags} {count op : Nat}

/-- The test for the opcode NUMEQUALVERIFY. -/
private theorem opTest : ∀ op < 256, (BitVec.zeroExtend 64 (BitVec.truncate 32 (word op)) ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 157#64)) = decide (op = 0x9d) := by decide +kernel

/-- The other opcodes go back to the loop. -/
theorem binaryCount (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (code : readLE m (sp + 180#64) 4 = word op) (byte : op < 256) (other : op ≠ 0x9d)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 12221, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 684 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.regs 2 = word count ∧
      t.mem = m) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have headers := headerCount (out := out) small
  have test := opTest op byte
  rw [decide_eq_false other] at test
  refine enterSlice countPart countCode 0 linked rfl (by decide) fun code' ex => ?_
  x86_steps 2 code' ex room [frame, vecAt, first, last, headers, code, test, alt, altEnd,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- NUMEQUALVERIFY checks the index of the top element. -/
theorem verifyIndex (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 1))) (small : count ≤ 8000511)
    (code : readLE m (sp + 180#64) 4 = 157#64) :
    CheckedArrives p ⟨evalEntry + 12221, r, f, m, fs⟩ (fun t => ∃ g,
      Calling sp fs g m coreAMD64StackRangeBase (evalEntry + 12632) t ∧ t.regs 7 = out ∧
      t.regs 6 = out + word (24 * (count + 1)) ∧ t.regs 2 = word count ∧
      g 3 = word (24 * (count + 1)) ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have headers := headerCount (out := out) (count := count + 1) (by omega)
  have whole := linked
  refine enterSlice countPart countCode 0 linked rfl (by decide) fun code' ex => ?_
  x86_steps 1 code' ex room [frame, vecAt, first, last, headers, code]
  rw [ite_eq_left (by decide)]
  refine enterSlice testPart testCode 0 whole rfl (by decide) fun code' ex => ?_
  x86_steps 1 code' ex room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, ?_, ?_, frame,
    rfl⟩
  · dsimp only
    rw [← Counts.add]
    rw [BitVec.add_assoc, show word 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]
    rfl
  · exact Counts.distance ..

/-- The number one passes the test. -/
theorem verifyOne (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (size : r 3 = word (24 * (count + 1)))
    (source : UserSpan p.readable (out + word (24 * count)) 24)
    (begin_ : readLE m (out + word (24 * count)) 8 = a)
    (end_ : readLE m (out + word (24 * count) + 8#64) 8 = a + word 1)
    (can : UserSpan p.readable a 1) (byte : readLE m a 1 = 1) :
    CheckedArrives p ⟨evalEntry + 12632, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 12710 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.mem = m) := by
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable (out + word (24 * count)) 8 := by
    simpa using source.field 0 8 (by decide)
  have place : out + (word (24 * (count + 1)) + 18446744073709551592#64) =
      out + word (24 * count) := by
    rw [show 24 * (count + 1) = 24 * count + 24 from rfl, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  have place8 : out + (word (24 * (count + 1)) + 18446744073709551600#64) =
      out + (word (24 * count) + 8#64) := by
    rw [← BitVec.add_assoc out (word _) 8#64, ← place]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [BitVec.add_assoc] at s8 end_
  have more : (a + word 1 == a) = false := by
    simp
  refine enterSlice testPart testCode 9 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, vecAt, first, size, place, place8, begin_, end_, more,
    Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte]
  have start : a + BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = a := BitVec.add_zero a
  x86_steps 2 code ex room [frame, start, byte]
  rw [ite_eq_right (by decide)]
  x86_steps 2 code ex room [frame]
  x86_steps 1 code ex room [frame]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    same_store vecAt⟩

/-- The number zero does not. -/
theorem verifyZero (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (size : r 3 = word (24 * (count + 1)))
    (source : UserSpan p.readable (out + word (24 * count)) 24)
    (begin_ : readLE m (out + word (24 * count)) 8 = a)
    (end_ : readLE m (out + word (24 * count) + 8#64) 8 = a)
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 12632, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 14)) := by
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable (out + word (24 * count)) 8 := by
    simpa using source.field 0 8 (by decide)
  have place : out + (word (24 * (count + 1)) + 18446744073709551592#64) =
      out + word (24 * count) := by
    rw [show 24 * (count + 1) = 24 * count + 24 from rfl, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  have place8 : out + (word (24 * (count + 1)) + 18446744073709551600#64) =
      out + (word (24 * count) + 8#64) := by
    rw [← BitVec.add_assoc out (word _) 8#64, ← place]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [BitVec.add_assoc] at s8 end_
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice testPart testCode 9 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [top, frame, vecAt, first, size, place, place8, begin_, end_, errAt, alt,
    altEnd, null, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
