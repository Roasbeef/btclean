import BtcLean.Impl.ISA.RV64.CoreEvalMultiCleanCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiCountCode
import BtcLean.Impl.ISA.RV64.CoreEvalStatic

/-!
  # The end of CHECKMULTISIG on RV64

  One element is left from the operands. The rule about it is part of
  consensus since BIP147. Then the answer replaces it, and CHECKMULTISIGVERIFY
  removes a true answer again. At the end the script code is released.

  Checked claims:
  * The steps from +12092 to the end of the opcode, for both answers and for
    the errors.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp out head a data alt altEnd : Word} {E : EvalCall}
  {r : Nat → Word} {n cap : Nat} {ok verify : Bool} {flags : Script.Flags}

/-- The flag of the rule about the last operand. -/
private theorem dummyFlag (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags &&& 16#64 = if flags.nullDummy then 16#64 else 0#64 := by
  cases flags
  decide +revert +kernel

/-- A nonempty extra element is an error. -/
private theorem dummyFail (linked : Linked p m) (hold : Regs (endLive E ok) r) (some : E.err ≠ 0)
    (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨Part.many.base + 132#64, r, m⟩ (fun t => Regs (endLive E ok) t.regs ∧
      t.pc = evalEntry + 11146 ∧ t.mem = storeLE 4 m E.err 27) := by
  have ex := (linked_part linked .many).2
  replace linked := (linked_part linked .many).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  have null : (E.err == 0#64) = false := by simpa using some
  rv_steps 3 linked ex linked [r19, null, bne]
  refine ⟨_, .refl, ?_, by dsimp only; decide, rfl⟩
  simp [Regs, endLive, put_apply, *]

/-- With the rule in force a nonempty element ends the opcode. -/
theorem dummyTest (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (endLive E ok) r) (end_ : r 26 = head + 24#64)
    (flagsAt : readLE m (E.sp + 56#64) 8 = X86.Eval.Consensus.argument flags)
    (some : E.err ≠ 0) (write : DataAccess p.writable E.err 4)
    (source : Span p.readable head 24) (level : head.toNat % 8 = 0) (begin_ : readLE m head 8 = a)
    (stop_ : readLE m (head + 8#64) 8 = a + word n) (small : n < 2 ^ 32) :
    CheckedArrives p ⟨evalEntry + 12092, r, m⟩ (fun t => Regs (endLive E ok) t.regs ∧
      if flags.nullDummy ∧ n ≠ 0 then t.pc = evalEntry + 11146 ∧ t.mem = storeLE 4 m E.err 27
      else t.pc = evalEntry + 12110 ∧ t.mem = m) := by
  have full := linked
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  have s8 := field_access source level 8#64 8 (by decide) (by decide)
  have s0 := first_access source level 8 (by decide) (by decide)
  have back : head + 24#64 + 18446744073709551592#64 = head := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have back' : head + 24#64 + 18446744073709551600#64 = head + 8#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [show evalEntry + 12092 = Part.clean.base + 102 by decide]
  cases mode : flags.nullDummy
  · rv_steps 1 linked ex room [r2, flagsAt, dummyFlag, mode, Bool.false_eq_true,
      show (0#64 == 0#64) = true from rfl] 120
    refine ⟨_, .refl, ?_, ?_⟩
    · simp [Regs, endLive, put_apply, *]
    · simp only [false_and, ↓reduceIte, and_true]
      decide
  · rv_steps 1 linked ex room [r2, flagsAt, dummyFlag, mode,
      show (16#64 == 0#64) = false from rfl] 120
    by_cases none : n = 0
    · subst none
      have zero : a + word 0 = a := BitVec.add_zero a
      rv_steps 1 linked ex room [end_, back, back', begin_, stop_, bne, zero,
        beq_self_eq_true] 120
      refine ⟨_, .refl, ?_, ?_⟩
      · simp [Regs, endLive, put_apply, *]
      · simp only [and_true]
        decide
    · rv_steps 1 linked ex room [end_, back, back', begin_, stop_, bne,
        X86.Counts.differ a (n := n) (by omega) (by omega)] 120
      refine enterPart .many 132 full (by decide) fun code exT => ?_
      clear code exT
      refine joinPath (dummyFail (ok := ok) full ?_ some write) rfl ?_
      · simp [Regs, endLive, put_apply, *]
      · rintro t ⟨live, pc, mem⟩
        simp only [ne_eq, none, not_false_eq_true, ↓reduceIte]
        exact ⟨live, pc, mem⟩

/-- The element is removed by popstack. -/
theorem dummyPop (linked : Linked p m) (hold : Regs (endLive E ok) r) :
    CheckedArrives p ⟨evalEntry + 12110, r, m⟩ (fun t =>
      Calling E.sp r m coreRV64PopStackBase (evalEntry + 12116) t ∧ t.regs 10 = E.vec) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  rw [show evalEntry + 12110 = Part.clean.base + 120 by decide]
  rv_steps 1 linked ex linked [r9]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, show Part.clean.base + 126#64 = _ by decide, r2,
    by simp [saved, put_apply]⟩, by simp [put_apply]⟩

/-- The answer is pushed from one of two static vectors. -/
theorem answerPush (linked : Linked p m) (hold : Regs (endLive E ok) r) :
    CheckedArrives p ⟨evalEntry + 12116, r, m⟩ (fun t =>
      Calling E.sp r m coreRV64StackPushBase (if ok then evalEntry + 12872 else evalEntry + 12134)
        t ∧ t.regs 10 = E.vec ∧ t.regs 11 = answerAt ok) := by
  have full := linked
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  rw [show evalEntry + 12116 = Part.clean.base + 126 by decide]
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at r8 ⊢
    rv_steps 2 linked ex linked [r8, r9, bne, show (0#64 == 0#64) = true from rfl]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, show Part.clean.base + 144#64 = _ by decide, r2,
      by simp [saved, put_apply]⟩, by simp [put_apply],
      by simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]; decide⟩
  · simp only [↓reduceIte] at r8 ⊢
    rv_steps 1 linked ex linked [r8, r9, bne, show (1#64 == 0#64) = false from rfl]
    refine enterPart .truth 0 full (by decide) fun code exT => ?_
    simp only [Part.image] at code exT
    rv_steps 1 code exT linked [r9]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, show Part.truth.base + 14#64 = _ by decide, r2,
      by simp [saved, put_apply]⟩, by simp [put_apply],
      by simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]; decide⟩

/-- The byte of OP_CHECKMULTISIG or OP_CHECKMULTISIGVERIFY. -/
def codeOf (verify : Bool) : Word := if verify then 175#64 else 174#64

/-- After a true answer CHECKMULTISIGVERIFY calls popstack once more. -/
theorem afterTrue (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (endLive E ok) r) (opcode : readLE m (E.sp + 204#64) 4 = codeOf verify) :
    CheckedArrives p ⟨evalEntry + 12872, r, m⟩ (fun t =>
      if verify then Calling E.sp r m coreRV64PopStackBase (evalEntry + 12888) t ∧
        t.regs 10 = E.vec
      else t.pc = evalEntry + 12144 ∧ t.mem = m ∧ Regs (endLive E ok) t.regs) := by
  have ex := (linked_part linked .truth).2
  replace linked := (linked_part linked .truth).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  rw [show evalEntry + 12872 = Part.truth.base + 14 by decide]
  cases verify
  · have test : (BitVec.signExtend 64 (BitVec.truncate 32 (codeOf false)) == 175#64) = false := by
      decide
    rv_steps 1 linked ex room [r2, opcode, test, bne]
    refine ⟨_, .refl, by dsimp only; decide, rfl, ?_⟩
    simp [Regs, endLive, put_apply, *]
  · have test : (BitVec.signExtend 64 (BitVec.truncate 32 (codeOf true)) == 175#64) = true := by
      decide
    rv_steps 2 linked ex room [r2, r9, opcode, test, bne]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, show Part.truth.base + 30#64 = _ by decide, r2,
      by simp [saved, put_apply]⟩, by simp [put_apply]⟩

/-- The second removal is followed by the release. -/
theorem afterPop (linked : Linked p m) (hold : Regs (endLive E ok) r) :
    CheckedArrives p ⟨evalEntry + 12888, r, m⟩ (fun t => t.pc = evalEntry + 12144 ∧ t.mem = m ∧
      Regs (endLive E ok) t.regs) := by
  have ex := (linked_part linked .truth).2
  replace linked := (linked_part linked .truth).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  rw [show evalEntry + 12888 = Part.truth.base + 30 by decide]
  rv_steps 1 linked ex linked [r9]
  refine ⟨_, .refl, by dsimp only; decide, rfl, ?_⟩
  simp [Regs, endLive, put_apply, *]

/-- After a false answer CHECKMULTISIGVERIFY fails. -/
theorem afterFalse (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (endLive E ok) r) (some : E.err ≠ 0) (write : DataAccess p.writable E.err 4)
    (opcode : readLE m (E.sp + 204#64) 4 = codeOf verify) :
    CheckedArrives p ⟨evalEntry + 12134, r, m⟩ (fun t => Regs (endLive E ok) t.regs ∧
      if verify then t.pc = evalEntry + 11146 ∧ t.mem = storeLE 4 m E.err 12
      else t.pc = evalEntry + 12144 ∧ t.mem = m) := by
  have full := linked
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  have null : (E.err == 0#64) = false := by simpa using some
  rw [show evalEntry + 12134 = Part.clean.base + 144 by decide]
  cases verify
  · have test : (BitVec.signExtend 64 (BitVec.truncate 32 (codeOf false)) == 175#64) = false := by
      decide
    rv_steps 1 linked ex room [r2, opcode, test] 154
    refine ⟨_, .refl, ?_, by dsimp only; decide, rfl⟩
    simp [Regs, endLive, put_apply, *]
  · have test : (BitVec.signExtend 64 (BitVec.truncate 32 (codeOf true)) == 175#64) = true := by
      decide
    rv_steps 1 linked ex room [r2, opcode, test] 154
    refine enterPart .many 46 full (by decide) fun code exT => ?_
    simp only [Part.image] at code exT
    rv_steps 3 code exT room [r19, null, bne]
    refine ⟨_, .refl, ?_, by dsimp only; decide, rfl⟩
    simp [Regs, endLive, put_apply, *]

/-- The script code is released at the end of the opcode. -/
theorem release (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : Regs (endLive E ok) r)
    (field : readLE m (E.sp + 924#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 30) (ptr : cap ≠ 0 → readLE m (E.sp + 896#64) 8 = data) :
    CheckedArrives p ⟨evalEntry + 12144, r, m⟩ (fun t => t.mem = m ∧
      Regs (endLive E ok) t.regs ∧ if cap = 0 then t.pc = evalEntry + 3884
      else t.pc = HeapService.free.base ∧ t.regs 1 = evalEntry + 12170 ∧ t.regs 10 = data) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  rw [show evalEntry + 12144 = Part.clean.base + 154 by decide]
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    rv_steps 2 linked ex room [r2, field, X86.Counts.signed (n := n) (by omega),
      X86.Counts.value (n := n) (by omega), show ¬28 < n by omega]
    simp only [none, ↓reduceIte]
    refine ⟨_, .refl, rfl, ?_, by dsimp only; decide⟩
    simp [Regs, endLive, put_apply, *]
  · rw [sizeField, ite_eq_right none] at field
    rv_steps 2 linked ex room [r2, field, X86.Counts.signed (n := n + 29) (by omega),
      X86.Counts.value (n := n + 29) (by omega), show 28 < n + 29 by omega, ptr none]
    simp only [none, ↓reduceIte]
    refine ⟨_, .refl, rfl, ?_, by dsimp only [HeapService.base]; decide,
      show Part.clean.base + 180#64 = _ by decide, by simp [put_apply]⟩
    simp [Regs, endLive, put_apply, *]

/-- The end of the opcode after the release. -/
theorem released (linked : Linked p m) (hold : Regs (endLive E ok) r) :
    CheckedArrives p ⟨evalEntry + 12170, r, m⟩ (fun t => t.pc = evalEntry + 3884 ∧ t.mem = m ∧
      Regs (endLive E ok) t.regs) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r27⟩ := endLive_all hold
  rw [show evalEntry + 12170 = Part.clean.base + 180 by decide]
  rv_steps 1 linked ex linked [r9]
  refine ⟨_, .refl, by dsimp only; decide, rfl, ?_⟩
  simp [Regs, endLive, put_apply, *]

/-- After an error the script code is released as well. -/
theorem failedFree (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (field : readLE m (sp + 924#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 30) (ptr : cap ≠ 0 → readLE m (sp + 896#64) 8 = data) :
    CheckedArrives p ⟨evalEntry + 11146, r, m⟩ (fun t =>
      if cap = 0 then t.pc = evalEntry + 11156 ∧ t.mem = m ∧ ∀ j ∈ 2 :: saved, t.regs j = r j
      else Calling sp r m HeapService.free.base (evalEntry + 12512) t ∧ t.regs 10 = data) := by
  have full := linked
  have ex := (linked_part linked .leave).2
  replace linked := (linked_part linked .leave).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 11146 = Part.leave.base + 44 by decide]
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    rv_steps 1 linked ex room [top, field, X86.Counts.signed (n := n) (by omega),
      X86.Counts.value (n := n) (by omega), show ¬28 < n by omega] 54
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, rfl, by simp [saved, put_apply]⟩
  · rw [sizeField, ite_eq_right none] at field
    rv_steps 1 linked ex room [top, field, X86.Counts.signed (n := n + 29) (by omega),
      X86.Counts.value (n := n + 29) (by omega), show 28 < n + 29 by omega] 54
    refine enterPart .free 0 full (by decide) fun code exT => ?_
    simp only [Part.image] at code exT
    rv_steps 1 code exT room [top, ptr none]
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl,
      show Part.free.base + 12#64 = _ by decide, top, by simp [saved, put_apply]⟩,
      by simp [put_apply]⟩

/-- The common exit gets the alternative stack in its registers. -/
theorem failed {g : Nat → Word} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (same : ∀ j ∈ [2, 3, 4], r j = g j) (top : r 2 = sp)
    (altAt : readLE m (sp + 336#64) 8 = alt) (altEndAt : readLE m (sp + 344#64) 8 = altEnd)
    {o : Word} (at_ : o = 11156 ∨ o = 12512) :
    CheckedArrives p ⟨evalEntry + o, r, m⟩ (FailedAt g altEnd alt m) := by
  have full := linked
  have ex := (linked_part linked .leave).2
  replace linked := (linked_part linked .leave).1
  simp only [Part.image] at linked ex
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    at same
  have finish : CheckedArrives p ⟨Part.leave.base + 54#64, r, m⟩ (FailedAt g altEnd alt m) := by
    rv_steps 1 linked ex room [top, altAt, altEndAt]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply, same], rfl, rfl, rfl, rfl⟩
  rcases at_ with rfl | rfl
  · exact joinPath finish (by decide) fun _ done => done
  · refine enterPart .free 12 full (by decide) fun code exT => ?_
    simp only [Part.image] at code exT
    rv_steps 1 code exT room [top]
    refine enterPart .leave 54 full (by decide) fun code2 exT2 => ?_
    simp only [Part.image] at code2 exT2
    rv_steps 1 code2 exT2 room [top, altAt, altEndAt]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply, same], rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
