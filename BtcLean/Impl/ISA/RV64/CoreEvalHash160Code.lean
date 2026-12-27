import BtcLean.Impl.ISA.RV64.CoreEvalDigest
import BtcLean.Impl.ISA.RV64.CoreEvalDupCode

/-!
  # The code of the digests of HASH160 on RV64

  The handler clears a SHA-256 context in the frame and runs it. The inner
  digest goes to a buffer in the frame and from there to RIPEMD-160.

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

variable {p : Permissions} {m : Memory} {E : EvalCall} {a b head : Word} {r : Nat → Word}
  {n : Nat}

/-- The context is cleared and constructed. -/
theorem hash160Start (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 12938, r, m⟩ fun t =>
      Changes (spots E.sp [(1352#64, 104)]) m t.mem ∧
      Calling E.sp t.regs t.mem (constructEntry .sha256) (evalEntry + 13000) t ∧
      EvalHold E t.regs ∧ Regs [(8, E.sp + 1352#64), (20, r 20)] t.regs ∧
      t.regs 10 = E.sp + 1352#64 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .late 214 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 14 code ex room [r2]
  refine ⟨_, .refl, ?_, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply], rfl⟩
  repeat first
    | with_reducible exact Changes.refl
    | with_reducible refine X86.StackReads.spot ?_ _ (by decide)

/-- The top element goes to CSHA256::Write. -/
theorem hash160Write (linked : Linked p m) (hold : EvalHold E r) (r8 : r 8 = a)
    (r20 : r 20 = head) (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (begin_ : readLE m head 8 = b) (end_ : readLE m (head + 8#64) 8 = b + word n) :
    CheckedArrives p ⟨evalEntry + 13000, r, m⟩ fun t =>
      Calling E.sp t.regs m (writeEntry .sha256) (evalEntry + 13016) t ∧ EvalHold E t.regs ∧
      t.regs 8 = a ∧ t.regs 10 = a ∧ t.regs 11 = b ∧ t.regs 12 = word n := by
  obtain ⟨r2, -⟩ := hold.all
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  refine enterPiece .late 276 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r8, r20, begin_, end_, X86.Counts.distance, X86.Counts.span]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), r8, rfl, rfl, rfl⟩

/-- The size of the vector is checked, and the digest is requested. -/
theorem hash160Finalize (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (r8 : r 8 = a) (first : readLE m (E.sp + 816#64) 8 = b)
    (last : readLE m (E.sp + 824#64) 8 = b + 20#64) :
    CheckedArrives p ⟨evalEntry + 13016, r, m⟩ fun t =>
      Calling E.sp t.regs m (finalizeEntry .sha256) (evalEntry + 13042) t ∧ EvalHold E t.regs ∧
      Regs [(20, E.sp + 1560#64), (25, b)] t.regs ∧ t.regs 10 = a ∧
      t.regs 11 = E.sp + 1560#64 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .late 292 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, r8, first, last, bne, beq_self_eq_true]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply], rfl, rfl⟩

/-- The RIPEMD-160 constructor is called. -/
theorem hash160Second (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13042, r, m⟩ fun t =>
      Calling E.sp t.regs m (constructEntry (.short .ripemd160)) (evalEntry + 13052) t ∧
      EvalHold E t.regs ∧ Regs [(8, E.sp + 1152#64), (20, r 20), (25, r 25)] t.regs ∧
      t.regs 10 = E.sp + 1152#64 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .late 318 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r2]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply], rfl⟩

/-- The inner digest goes to CRIPEMD160::Write. -/
theorem hash160Feed (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13052, r, m⟩ fun t =>
      Calling E.sp t.regs m (writeEntry (.short .ripemd160)) (evalEntry + 13064) t ∧
      EvalHold E t.regs ∧ t.regs 25 = r 25 ∧ t.regs 10 = r 8 ∧ t.regs 11 = r 20 ∧
      t.regs 12 = word 32 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .late 328 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), rfl, rfl, rfl, rfl⟩

/-- The digest goes to the block of the result. -/
theorem hash160Last (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13064, r, m⟩ fun t =>
      Calling E.sp t.regs m (finalizeEntry (.short .ripemd160)) (evalEntry + 13070) t ∧
      EvalHold E t.regs ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 25 := by
  obtain ⟨r2, -⟩ := hold.all
  refine enterPiece .late 340 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    hold.keep (by simp [evalKept, put_apply]), rfl, rfl⟩

/-- The handler goes on with the release of the top element. -/
theorem hash160Done (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 13070, r, m⟩ fun t =>
      EvalSite E (evalEntry + 1812) t ∧ t.mem = m := by
  refine enterPiece .late 346 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
