import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps

/-!
  # The code of OP_NIP on RV64

  The handler moves the top header over the one below it, clears the place
  that it came from, releases the block of the removed element and moves the
  end of the stack back.

  Checked claims:
  * `nipFew`: with fewer than two elements the handler fails.
  * `nipMove`: the machine steps up to the release.
  * `nipBack` and `nipEnd`: the machine steps after it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def nipRaw := isa_region coreRV64EvalScript 4464 136
private def nipFailRaw := isa_region coreRV64EvalScript 14884 20

private def nipCode := nipRaw.val
private def nipFailCode := nipFailRaw.val

private def nipSlice : Slice := ⟨4464, nipCode, by decide +kernel, _, by decide +kernel,
  nipRaw.property⟩
private def nipFailSlice : Slice := ⟨14884, nipFailCode, by decide +kernel, _,
  by decide +kernel, nipFailRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {out head : Word}
  {r : Nat → Word} {count cap : Nat}

/-- OP_NIP finds fewer than two elements. -/
theorem nipFew : FewCode 4464 1 := by
  rv_few_code 1 nipSlice nipCode nipFailSlice nipFailCode 2794248

/-- OP_NIP moves the top header down. -/
theorem nipMove {a0 b0 b1 b2 : Word} {c : Nat} (b : Body p m E out (count + 2) cap)
    (hold : EvalHold E r) (at_ : head = out + word (24 * count))
    (h0 : readLE m head 8 = a0) (h2 : readLE m (head + 16#64) 8 = a0 + word c)
    (h3 : readLE m (head + 24#64) 8 = b0) (h4 : readLE m (head + 32#64) 8 = b1)
    (h5 : readLE m (head + 40#64) 8 = b2) :
    CheckedArrives p ⟨evalEntry + 4464, r, m⟩ (fun t => Changes [(head, 48)] m t.mem ∧
      (readLE t.mem head 8 = b0 ∧ readLE t.mem (head + 8#64) 8 = b1 ∧
      readLE t.mem (head + 16#64) 8 = b2 ∧ readLE t.mem (head + 24#64) 8 = 0 ∧
      readLE t.mem (head + 32#64) 8 = 0 ∧ readLE t.mem (head + 40#64) 8 = 0) ∧
      EvalHold E t.regs ∧
      if a0 = 0 then t.pc = evalEntry + 4544 ∧ t.regs 15 = head + 48#64
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 4538 ∧ t.regs 10 = a0 ∧
        t.regs 11 = word c) := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have fits := b.fits
  have small := b.small
  have room := b.room
  have first := b.first
  have last := b.last
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have R := b.read count 2 (by decide) fits
  have W := b.write count 2 (by decide) fits
  have even := b.even count
  rw [← at_] at R W even
  obtain ⟨⟨R0, R1, R2⟩, R3, R4, R5⟩ := twoFields R even
  obtain ⟨⟨W0, W1, W2⟩, W3, W4, W5⟩ := twoFields W even
  have test := manyBytes (count := count + 2) (k := 1) (by omega) (by omega)
  have front := fromFront 2 at_
  have ended := end_of (k := 2) at_
  simp only [Nat.reduceMul, BitVec.reduceToNat, word] at test front ended
  refine enterSlice nipSlice nipCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r9, first, last, X86.Counts.span, X86.Counts.distance, test]
  by_cases none : a0 = 0#64
  · subst none
    rv_steps 7 code ex room [front, h0, h2, h3, h4, h5, beq_self_eq_true]
    refine ⟨_, .refl, by rv_moves, ?_, hold.keep (by simp [evalKept, put_apply]), ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_norm [BitVec.add_zero]
    · exact ⟨by dsimp only; decide, ended⟩
  · have full : (a0 == 0#64) = false := by simpa using none
    rv_steps 8 code ex room [front, h0, h2, h3, h4, h5, full, X86.Counts.distance]
    refine ⟨_, .refl, by rv_moves, ?_, hold.keep (by simp [evalKept, put_apply]), ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_norm [BitVec.add_zero]
    · rw [ite_eq_right none]
      exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The cleared header leaves the stack, and the elements are counted. -/
theorem nipEnd (b : Body p m E out (count + 2) cap) (hold : EvalHold E r)
    (at_ : head = out + word (24 * count)) (ended : r 15 = head + 48#64)
    (h3 : readLE m (head + 24#64) 8 = 0) :
    CheckedArrives p ⟨evalEntry + 4544, r, m⟩ (fun t => Recounted E (count + 1) t ∧
      Changes [(E.vec + 8#64, 8)] m t.mem ∧ readLE t.mem (E.vec + 8#64) 8 = head + 24#64) := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have fits := b.fits
  have small := b.small
  have room := b.room
  have first := b.first
  have alt := b.alt
  have altEnd := b.altEnd
  have ratio := b.ratio
  have ratioRead := b.ratioRead
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have w8 := field_access b.writeVec b.evenVec 8#64 8 (by decide) (by decide)
  have R := b.read count 2 (by decide) fits
  have D := b.apart count 2 (by decide) fits
  have even := b.even count
  rw [← at_] at R D even
  have R3 := field_access R even 24#64 8 (by decide) (by decide)
  have elements := elementCount (count := count + 1) (by omega)
  have ended' := end_of (k := 1) at_
  have third_ : nipSlice.base + 2794248#64 = thirdAt := by decide
  have span : head + (24#64 + -out) = word (24 * (count + 1)) := by
    have := X86.Counts.span out (24 * (count + 1))
    rw [← this, ended', BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine enterSlice nipSlice nipCode 80 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, r9, ended, h3, first, alt, altEnd, ratio, third_, span, elements,
    beq_self_eq_true, otherField D, otherFirst D, X86.StackReads.beyond b.frameVec,
    X86.StackReads.beyondTop b.frameVec, otherFirst b.ratioVec]
  refine ⟨_, .refl, ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl, rfl,
    rfl, rfl⟩, ?_, X86.StackReads.eight _ _ _⟩
  exact .store (off := 0) List.mem_cons_self (by decide) (by simp) _ _

/-- After the release the end of the stack is read again. -/
theorem nipBack (b : Body p m E out (count + 2) cap) (hold : EvalHold E r)
    (at_ : head = out + word (24 * count)) :
    CheckedArrives p ⟨evalEntry + 4538, r, m⟩ (fun t => t.pc = evalEntry + 4544 ∧
      EvalHold E t.regs ∧ t.regs 15 = head + 48#64 ∧ t.mem = m) := by
  obtain ⟨-, -, -, r9, -⟩ := hold.all
  have fits := b.fits
  have room := b.room
  have last := b.last
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have R := b.read count 2 (by decide) fits
  have even := b.even count
  rw [← at_] at R even
  have R5 := field_access R even 40#64 8 (by decide) (by decide)
  have front := fromFront 2 at_
  have ended := end_of (k := 2) at_
  simp only [Nat.reduceMul, word] at front ended
  refine enterSlice nipSlice nipCode 74 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r9, last, front] 80
  exact ⟨_, .refl, by dsimp only; decide, hold.keep (by simp [evalKept, put_apply]), ended, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
