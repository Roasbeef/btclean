import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The end of CHECKSIGVERIFY on x86-64

  Checked claims:
  * A true answer leads to its removal. A false one gives the status 13.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def endRaw := isa_region coreAMD64EvalScript 13999 67
private def endCode := endRaw.val
private def endPart : Slice := ⟨13999, endCode, _, by decide +kernel, endRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo : Word} {r : Nat → Word}
  {f : Flags} {bit : Bool}

/-- The code tests the answer again. -/
theorem checkVerifyEnd (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (answer : r 14 = if bit then 1#64 else 0#64)
    (opcode : readLE m (sp + 180#64) 4 = word 0xad) (errAt : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 13999, r, f, m, fs⟩ (fun t =>
      if bit then t.pc = evalEntry + 12710 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 13) t) := by
  have null : (err == 0#64) = false := by simpa using some
  have named : (BitVec.zeroExtend 64 (BitVec.truncate 32 (word 0xad)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 173#64)) = true := by decide
  refine enterSlice endPart endCode 0 linked rfl (by decide) fun code ex => ?_
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 0#64))) == 0#64) = true := by decide
    x86_steps 5 code ex room [top, frame, opcode, named, answer, test, errAt, alt, altEnd, null,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
      by simp [put_apply, answer], rfl⟩
  · simp only [↓reduceIte] at answer ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 1#64))) == 0#64) = false := by decide
    x86_steps 2 code ex room [top, frame, opcode, named, answer, test, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
