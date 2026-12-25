import BtcLean.Impl.ISA.RV64.CoreEvalDigest
import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The code of the digests of HASH256 on RV64

  The handler runs SHA-256 twice in the same context. The inner digest goes
  to a buffer in the frame.

  Checked claims:
  * The machine steps around the six calls.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def twiceRaw := isa_region coreRV64EvalScript 13082 130
private def twiceCode := twiceRaw.val
private def twiceSlice : Slice := ⟨13082, twiceCode, by decide +kernel, _, by decide +kernel,
  twiceRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {a b head : Word} {r : Nat → Word}
  {n : Nat}

/-- The context is cleared and constructed. -/
theorem hash256Start (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13082, r, m⟩ fun t =>
      Changes (spots E.sp [(1456#64, 104)]) m t.mem ∧
      Calling E.sp t.regs t.mem (constructEntry .sha256) (evalEntry + 13144) t ∧
      EvalHold E t.regs ∧ Regs [(25, E.sp + 1456#64), (20, r 20)] t.regs ∧
      t.regs 10 = E.sp + 1456#64 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterSlice twiceSlice twiceCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 14 code ex room [r2]
  refine ⟨_, .refl, ?_, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply], rfl⟩
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)

/-- The top element goes to Write. -/
theorem hash256Write (linked : Linked p m) (hold : EvalHold E r) (r25 : r 25 = a)
    (r20 : r 20 = head) (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (begin_ : readLE m head 8 = b) (end_ : readLE m (head + 8#64) 8 = b + word n) :
    CheckedArrives p ⟨evalEntry + 13144, r, m⟩ fun t =>
      Calling E.sp t.regs m (writeEntry .sha256) (evalEntry + 13160) t ∧ EvalHold E t.regs ∧
      t.regs 25 = a ∧ t.regs 10 = a ∧ t.regs 11 = b ∧ t.regs 12 = word n := by
  obtain ⟨r2, -⟩ := hold.all
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  refine enterSlice twiceSlice twiceCode 62 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [r25, r20, begin_, end_, X86.Counts.distance, X86.Counts.span]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), r25, rfl, rfl, rfl⟩

/-- The size of the vector is checked, and the inner digest is requested. -/
theorem hash256Finalize (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (r25 : r 25 = a) (first : readLE m (E.sp + 816#64) 8 = b)
    (last : readLE m (E.sp + 824#64) 8 = b + 32#64) :
    CheckedArrives p ⟨evalEntry + 13160, r, m⟩ fun t =>
      Calling E.sp t.regs m (finalizeEntry .sha256) (evalEntry + 13186) t ∧ EvalHold E t.regs ∧
      Regs [(8, E.sp + 1592#64), (20, b), (25, a)] t.regs ∧ t.regs 10 = a ∧
      t.regs 11 = E.sp + 1592#64 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterSlice twiceSlice twiceCode 78 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r25, first, last, bne, beq_self_eq_true]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, r25], rfl, rfl⟩

/-- The context starts again. -/
theorem hash256Reset (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13186, r, m⟩ fun t =>
      Calling E.sp t.regs m CoreSha.Service.reset.base (evalEntry + 13192) t ∧
      EvalHold E t.regs ∧ Regs [(8, r 8), (20, r 20)] t.regs ∧ t.regs 10 = r 25 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterSlice twiceSlice twiceCode 104 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply], rfl⟩

/-- The inner digest goes to Write. -/
theorem hash256Feed (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13192, r, m⟩ fun t =>
      Calling E.sp t.regs m (writeEntry .sha256) (evalEntry + 13202) t ∧
      EvalHold E t.regs ∧ t.regs 20 = r 20 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 8 ∧
      t.regs 12 = word 32 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterSlice twiceSlice twiceCode 110 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), rfl, rfl, rfl, rfl⟩

/-- The digest goes to the block of the result. -/
theorem hash256Last (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13202, r, m⟩ fun t =>
      Calling E.sp t.regs m (finalizeEntry .sha256) (evalEntry + 13208) t ∧
      EvalHold E t.regs ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 20 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterSlice twiceSlice twiceCode 120 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), rfl, rfl⟩

/-- The handler goes on with the release of the top element. -/
theorem hash256Done (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13208, r, m⟩ fun t =>
      EvalSite E (evalEntry + 1812) t ∧ t.mem = m := by
  refine enterSlice twiceSlice twiceCode 126 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
