import BtcLean.Impl.ISA.RV64.CoreScriptHashCopyCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashEnterCode

/-!
  # The second EvalScript call on RV64

  VerifyScript runs the locking script on the stack that the unlocking
  script has left.

  Checked claims:
  * The execution data is cleared, and the arguments are the stack, the
    locking script, the flags and the checker.
  * After a failure VerifyScript goes to the release of both stacks.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs evalEntry)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word} {a b c : Word}

/-- The first part of the execution data is cleared. -/
theorem lockFirst (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.main r) :
    CheckedArrives p ⟨verifyEntry + 254, r, m⟩ fun t =>
      Regs R.main t.regs ∧ t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = verifyEntry + 276 ∧
      t.regs 10 = R.sp + 345#64 ∧ t.regs 12 = word 32 ∧
      Changes (spots R.sp [(344#64, 128)]) m t.mem := by
  have r2 := (mainRegs hold).1
  refine enterPiece .start 254 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2]
  exact ⟨_, .refl, keepRegs hold (by rv_kept), by dsimp only; decide, rfl, rfl, rfl, by rv_spots⟩

/-- The second part is cleared. -/
theorem lockSecond (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.main r) :
    CheckedArrives p ⟨verifyEntry + 276, r, m⟩ fun t =>
      Regs R.main t.regs ∧ t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = verifyEntry + 302 ∧
      t.regs 10 = R.sp + 386#64 ∧ t.regs 12 = word 32 ∧
      Changes (spots R.sp [(344#64, 128)]) m t.mem := by
  have r2 := (mainRegs hold).1
  refine enterPiece .start 276 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex room [r2]
  exact ⟨_, .refl, keepRegs hold (by rv_kept), by dsimp only; decide, rfl, rfl, rfl, by rv_spots⟩

/-- The arguments of the second call are ready. -/
theorem lockCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.main r) :
    CheckedArrives p ⟨verifyEntry + 302, r, m⟩ fun t =>
      Regs R.main t.regs ∧ t.pc = evalEntry ∧ t.regs 1 = verifyEntry + 328 ∧
      Regs (callRegs R R.lock (R.sp + 344#64)) t.regs ∧
      Changes (spots R.sp [(344#64, 128)]) m t.mem := by
  obtain ⟨r2, -, -, -, r8, r18, r19, r20, r9, r23, r26⟩ := mainRegs hold
  refine enterPiece .start 302 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex room [r2, r26, r8, r23, r9, r20]
  exact ⟨_, .refl, keepRegs hold (by rv_kept), by dsimp only; decide, rfl,
    by simp [Regs, callRegs, put_apply], by rv_spots⟩

/-- The registers after the second call has succeeded. -/
def VerifyCall.tested (R : VerifyCall) : List (Nat × Word) := R.main ++ [(21, 1)]

/-- The second call has succeeded. -/
theorem lockPassed (linked : Linked p m) (hold : Regs R.main r) (value : r 10 = 1) :
    CheckedArrives p ⟨verifyEntry + 328, r, m⟩ fun t =>
      t.pc = verifyEntry + 334 ∧ Regs R.tested t.regs ∧ t.mem = m := by
  have one : r 10 = 1#64 := value
  have some : (1#64 == 0#64) = false := by decide
  refine enterPiece .start 328 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [one, some, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, joinRegs (keepRegs hold (by rv_kept))
    (by simp [Regs, put_apply]), rfl⟩

/-- The registers at the release of both stacks. The headers of the copy are
in registers. -/
def VerifyCall.leaving (R : VerifyCall) (a b c verdict : Word) : List (Nat × Word) :=
  R.held ++ [(9, R.flags), (23, a), (22, b), (27, c - a), (21, verdict)]

/-- The second call has failed. -/
theorem lockFailed (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.main r)
    (value : r 10 = 0) (first : readLE m (R.sp + 80#64) 8 = a)
    (last : readLE m (R.sp + 88#64) 8 = b) (stop : readLE m (R.sp + 96#64) 8 = c) :
    CheckedArrives p ⟨verifyEntry + 328, r, m⟩ fun t =>
      t.pc = verifyEntry + 380 ∧ Regs (R.leaving a b c 0) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, r23, r26⟩ := mainRegs hold
  refine enterPiece .start 328 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [value, beq_self_eq_true, ↓reduceIte]
  refine enterPiece .tests 106 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, first, last, stop]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.leaving, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r9, r2, BitVec.sub_eq_add_neg], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
