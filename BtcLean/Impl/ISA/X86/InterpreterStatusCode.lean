import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The code of the opcodes that only fail or do nothing on x86-64

  Each failure loads both pointers of the alternative stack, stores its
  status and goes to the common exit.

  Checked claims:
  * OP_RETURN stores the status 3 and an unknown opcode the status 15.
  * OP_ELSE and OP_ENDIF without an open conditional store the status 19.
  * An upgradable NOP goes back to the loop if the policy flag against it is
    off.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def returnRaw := isa_region coreAMD64EvalScript 5266 44
private def nopRaw := isa_region coreAMD64EvalScript 2393 57
private def elseRaw := isa_region coreAMD64EvalScript 7294 28
private def endRaw := isa_region coreAMD64EvalScript 7103 28
private def elseEmptyRaw := isa_region coreAMD64EvalScript 11559 30
private def endEmptyRaw := isa_region coreAMD64EvalScript 10948 30

private def returnCode := returnRaw.val
private def nopCode := nopRaw.val
private def elseCode := elseRaw.val
private def endCode := endRaw.val
private def elseEmptyCode := elseEmptyRaw.val
private def endEmptyCode := endEmptyRaw.val

private def returnSlice : Slice := ⟨5266, returnCode, _, by decide +kernel, returnRaw.property⟩
private def nopSlice : Slice := ⟨2393, nopCode, _, by decide +kernel, nopRaw.property⟩
private def elseSlice : Slice := ⟨7294, elseCode, _, by decide +kernel, elseRaw.property⟩
private def endSlice : Slice := ⟨7103, endCode, _, by decide +kernel, endRaw.property⟩
private def elseEmptySlice : Slice :=
  ⟨11559, elseEmptyCode, _, by decide +kernel, elseEmptyRaw.property⟩
private def endEmptySlice : Slice :=
  ⟨10948, endEmptyCode, _, by decide +kernel, endEmptyRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo : Word}
  {r : Nat → Word} {f : Flags}

/-- OP_RETURN fails. -/
theorem returnFailed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 5266, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 3)) := by
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice returnSlice returnCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, first, last, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- An opcode without a meaning fails. -/
theorem invalidFailed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 1269, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 15)) := by
  have null : (err == 0#64) = false := by simpa using some
  refine enterPiece .loop 779 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  x86_steps 3 code ex room [top, frame, errAt, first, last, null, Bool.false_eq_true,
    ↓reduceIte] 854
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- OP_ELSE without an open conditional fails. -/
theorem elseEmpty (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4)
    (depth : readLE m (sp + 96#64) 4 = 0) :
    CheckedArrives p ⟨evalEntry + 7294, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 19)) := by
  have null : (err == 0#64) = false := by simpa using some
  have zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) = true := by decide
  have whole := linked
  refine enterSlice elseSlice elseCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, depth, first, last, zero, ↓reduceIte]
  refine enterSlice elseEmptySlice elseEmptyCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- OP_ENDIF without an open conditional fails. -/
theorem endEmpty (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (errAt : readLE m (sp + 152#64) 8 = err) (first : readLE m (sp + 320#64) 8 = altLo)
    (last : readLE m (sp + 328#64) 8 = altHi) (some : err ≠ 0) (write : UserSpan p.writable err 4)
    (depth : readLE m (sp + 96#64) 4 = 0) :
    CheckedArrives p ⟨evalEntry + 7103, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 19)) := by
  have null : (err == 0#64) = false := by simpa using some
  have zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) == 0#64) = true := by decide
  have whole := linked
  refine enterSlice endSlice endCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, depth, first, last, zero, ↓reduceIte]
  refine enterSlice endEmptySlice endEmptyCode 0 whole rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl, rfl⟩

/-- An upgradable NOP goes back to the loop. -/
theorem nopNext (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (consensus : BitVec.truncate 8 (readLE m (sp + 104#64) 1) &&& 128#8 = 0#8)
    (first : readLE m (sp + 320#64) 8 = altLo) (last : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 2393, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 652 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = altHi ∧ t.regs 15 = altLo ∧ t.mem = m) := by
  have zero : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) == 0#64) =
      true := by decide
  refine enterSlice nopSlice nopCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, first, last, consensus, zero, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, rfl, rfl,
    rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
