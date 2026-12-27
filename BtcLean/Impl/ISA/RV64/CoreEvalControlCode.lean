import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The code of opcodes that fail or do nothing on RV64

  An opcode without a meaning, OP_RETURN, and OP_ELSE or OP_ENDIF without an
  open conditional store a status and go to the common exit.

  Checked claims:
  * Each of these places stores its status and returns false.
  * `nopNext`: without the policy against upgradable NOPs such an opcode goes
    on to the size check.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def nopRaw := isa_region coreRV64EvalScript 1520 14
private def returnRaw := isa_region coreRV64EvalScript 5164 24
private def elseRaw := isa_region coreRV64EvalScript 2516 12
private def elseFailRaw := isa_region coreRV64EvalScript 14750 16
private def endRaw := isa_region coreRV64EvalScript 4416 12
private def endFailRaw := isa_region coreRV64EvalScript 13778 16

private def nopCode := nopRaw.val
private def returnCode := returnRaw.val
private def elseCode := elseRaw.val
private def elseFailCode := elseFailRaw.val
private def endCode := endRaw.val
private def endFailCode := endFailRaw.val

private def nopSlice : Slice := ⟨1520, nopCode, by decide +kernel, _, by decide +kernel,
  nopRaw.property⟩
private def returnSlice : Slice := ⟨5164, returnCode, by decide +kernel, _, by decide +kernel,
  returnRaw.property⟩
private def elseSlice : Slice := ⟨2516, elseCode, by decide +kernel, _, by decide +kernel,
  elseRaw.property⟩
private def elseFailSlice : Slice := ⟨14750, elseFailCode, by decide +kernel, _,
  by decide +kernel, elseFailRaw.property⟩
private def endSlice : Slice := ⟨4416, endCode, by decide +kernel, _, by decide +kernel,
  endRaw.property⟩
private def endFailSlice : Slice := ⟨13778, endFailCode, by decide +kernel, _,
  by decide +kernel, endFailRaw.property⟩

/-- The machine code from the offset `place` stores the status `status` and
goes to the common exit. -/
def Fails (p : Permissions) (place status : Nat) (m : Memory) (sp : Word) : Prop :=
  ∀ {err altHi altLo : Word} {r : Nat → Word}, r 2 = sp → r 19 = err →
    readLE m (sp + 336#64) 8 = altLo → readLE m (sp + 344#64) 8 = altHi → err ≠ 0 →
    DataAccess p.writable err 4 →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 place, r, m⟩
      (FailedAt r altHi altLo (storeLE 4 m err (word status)))

variable {p : Permissions} {m : Memory} {sp altHi altLo vec out flags : Word}
  {r : Nat → Word} {count : Nat}

/-- An opcode without a meaning. -/
theorem invalidFailed (linked : Linked p m) (room : Room p 65776 1744 0 sp) :
    Fails p 840 15 m sp := by
  intro err altHi altLo r top errAt first last some write
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + BitVec.ofNat 64 840 = Piece.loop.base + 604 by decide]
  have null : (err == 0#64) = false := by simpa using some
  rv_steps 3 linked ex room [top, first, last, errAt, null] 302
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_RETURN. -/
theorem returnFailed (linked : Linked p m) (room : Room p 65776 1744 0 sp) :
    Fails p 5164 3 m sp := by
  intro err altHi altLo r top errAt first last some write
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice returnSlice returnCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, first, last, errAt, null, bne]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_ELSE without an open conditional. -/
theorem elseEmpty (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (depth : readLE m (sp + 96#64) 8 = 0) : Fails p 2516 19 m sp := by
  intro err altHi altLo r top errAt first last some write
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice elseSlice elseCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, first, last, depth, bne, beq_self_eq_true]
  refine enterSlice elseFailSlice elseFailCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_ENDIF without an open conditional. -/
theorem endEmpty (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (depth : readLE m (sp + 96#64) 8 = 0) : Fails p 4416 19 m sp := by
  intro err altHi altLo r top errAt first last some write
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice endSlice endCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, first, last, depth, bne, beq_self_eq_true]
  refine enterSlice endFailSlice endFailCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- An upgradable NOP goes on to the size check. -/
theorem nopNext (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (flagsAt : readLE m (sp + 56#64) 8 = flags) (off : flags &&& 128#64 = 0#64)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 1520, r, m⟩ (fun t =>
      t.pc = evalEntry + 484 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 25 = altHi ∧
      t.regs 26 = altLo ∧ t.regs 12 = word count ∧ t.regs 20 = third ∧ t.mem = m) := by
  have whole := linked
  refine enterSlice nopSlice nopCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, flagsAt, off, alt, altEnd, beq_self_eq_true]
  refine enterPiece .loop 570 whole (by decide) fun code2 ex2 => ?_
  simp only [Piece.image] at code2 ex2
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : Piece.loop.base + 2798476#64 = thirdAt := by decide
  rv_steps 1 code2 ex2 room [vecAt, first, last, at_, ratio,
    elements out (show count ≤ 10000000 by omega)] 248
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
