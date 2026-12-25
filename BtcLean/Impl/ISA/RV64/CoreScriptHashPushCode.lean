import BtcLean.Impl.ISA.RV64.CoreScriptHashSecondCode

/-!
  # The push-only test and the exchange of the stacks on RV64

  For a script hash the unlocking script may only push data. Then the copy
  of the stack takes the place of the stack.

  Checked claims:
  * The call has the unlocking script as its argument.
  * After a failure the status is set and the headers of the copy are in
    registers.
  * After a success the two headers have changed places.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {a b c a' b' c' o : Word}

/-- The entry of the push-only test. -/
abbrev pushEntry : Word := coreRV64IsPushOnlyBase

/-- The three words of a stack header. -/
def Bounds (m : Memory) (sp o a b c : Word) : Prop :=
  readLE m (sp + o) 8 = a ∧ readLE m (sp + (o + 8#64)) 8 = b ∧
    readLE m (sp + (o + 16#64)) 8 = c

/-- The registers before both stacks are released. -/
def VerifyCall.closing (R : VerifyCall) (a b c verdict : Word) : List (Nat × Word) :=
  R.held ++ [(9, R.flags), (23, a), (22, b), (27, c), (21, verdict)]

/-- The call of the push-only test. -/
theorem pushCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.ruled r) :
    CheckedArrives p ⟨verifyEntry + 1162, r, m⟩ fun t =>
      t.pc = pushEntry ∧ t.regs 1 = verifyEntry + 1172 ∧ Regs R.ruled t.regs ∧
      t.regs 10 = R.sig ∧ t.mem = storeLE 8 m R.sp (R.sp + 104#64) := by
  obtain ⟨r2, -, -, -, -, -, r19, -⟩ := mainRegs (ruledRegs hold)
  refine enterPiece .redeem 114 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, r19]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by
    simp [VerifyCall.ruled, VerifyCall.tested, VerifyCall.main, VerifyCall.early,
      VerifyCall.held, VerifyCall.live, put_apply]), rfl, rfl⟩

/-- The unlocking script does more than push data. -/
theorem pushFailed (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.ruled r)
    (value : r 10 = 0) (some : R.err ≠ 0) (own : DataAccess p.writable R.err 4)
    (copy : Bounds m R.sp 80#64 a b c) :
    CheckedArrives p ⟨verifyEntry + 1172, r, m⟩ fun t =>
      t.pc = verifyEntry + 934 ∧ Regs (R.closing a b c 0) t.regs ∧
      t.mem = storeLE 4 m R.err 25#64 := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, r23, r26⟩ := mainRegs (ruledRegs hold)
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  have present : (R.err == 0#64) = false := by simpa using some
  refine enterPiece .redeem 124 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, c0, c1, c2, value, bne, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r8, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex room [r8]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r9, r2], rfl⟩

/-- The registers after the exchange. -/
def VerifyCall.swapped (R : VerifyCall) (b : Word) : List (Nat × Word) := R.tried ++ [(13, b)]

/-- The unlocking script only pushes data. The stack and its copy change
places. -/
theorem pushPassed (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.ruled r)
    (value : r 10 = 1#64) (main : Bounds m R.sp 56#64 a b c)
    (copy : Bounds m R.sp 80#64 a' b' c') (some : b' ≠ a') :
    CheckedArrives p ⟨verifyEntry + 1172, r, m⟩ fun t =>
      t.pc = verifyEntry + 1250 ∧ Regs (R.swapped b') t.regs ∧
      Changes (spots R.sp [(56#64, 24), (80#64, 24)]) m t.mem ∧
      Bounds t.mem R.sp 56#64 a' b' c' ∧ Bounds t.mem R.sp 80#64 a b c := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, r23, r26⟩ := mainRegs (ruledRegs hold)
  have r21 : r 21 = 1#64 := hold (21, 1) (by simp [VerifyCall.ruled, VerifyCall.tested])
  have r25 : r 25 = witnessFlag R.flags := hold (25, _) (by simp [VerifyCall.ruled])
  obtain ⟨a0, a1, a2⟩ := main
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at a1 a2 c1 c2
  have test : (a' == b') = false := beq_eq_false_iff_ne.mpr some.symm
  refine enterPiece .redeem 124 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, c0, c1, c2, value, oneTest, ↓reduceIte]
  rv_steps 7 code ex room [r2, a0, a1, a2, test, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, .refl, by dsimp only; decide, ?_, by rv_spots, ?_, ?_⟩
  · simp [Regs, VerifyCall.swapped, VerifyCall.tried, VerifyCall.held, VerifyCall.live, put_apply,
      r3, r4, r24, r8, r18, r19, r20, r9, r2, r21, r25, r26]
  all_goals
    simp only [Bounds, BitVec.reduceAdd]
    rv_norm [and_self]

end BtcLean.Impl.ISA.RV64.CoreScriptHash
