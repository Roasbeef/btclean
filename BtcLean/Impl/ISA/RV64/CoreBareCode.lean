import BtcLean.Impl.ISA.RV64.CoreScriptHashEndCode

/-!
  # The code of VerifyScript that only bare scripts reach on RV64

  If the locking script is not a script hash, VerifyScript has no third
  script to run. If the P2SH flag is off, it keeps no copy of the stack and
  skips both tests.

  Checked claims:
  * After the test for a script hash fails, only the witness is left to
    check, and only if the witness flag is set.
  * Without both flags the function goes from a true top element straight to
    the success exit.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}

/-- The registers of the exits after a script without P2SH rule. -/
private theorem endRegs {t : Nat → Word} (hold : Regs R.tested r)
    (kept : ∀ j ∈ [2, 3, 4, 24, 8, 18, 19, 20, 21], t j = r j) (off : t 9 = 0) :
    Regs R.ended t := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, -⟩ := mainRegs (headRegs hold)
  have r21 : r 21 = 1 := hold (21, 1) (by simp [VerifyCall.tested])
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at kept
  obtain ⟨t2, t3, t4, t24, t8, t18, t19, t20, t21⟩ := kept
  simp [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live, t2, t3, t4, t24, t8, t18, t19,
    t20, t21, off, r2, r3, r4, r24, r8, r18, r19, r20, r21]

/-- The locking script is not a script hash. -/
theorem bareReturn (linked : Linked p m) (hold : Regs R.ruled r) (value : r 10 = 0#64)
    (clean : R.flags &&& 256#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 888, r, m⟩ fun t =>
      t.pc = verifyEntry + (if witnessFlag R.flags = 0 then 988 else 902) ∧
      Regs R.ended t.regs ∧ t.mem = m := by
  have r9 : r 9 = R.flags := (mainRegs (ruledRegs hold)).2.2.2.2.2.2.2.2.1
  have r25 : r 25 = witnessFlag R.flags := hold (25, _) (by simp [VerifyCall.ruled])
  refine enterPiece .tests 278 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex linked [value, r9, clean, bne, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r25]
  have regs := endRegs (t := put r 9 (R.flags &&& 256#64)) (headRegs hold)
    (by simp [put_apply]) (by simp [put_apply, clean])
  rw [clean] at regs
  by_cases off : witnessFlag R.flags = 0#64
  · have test : (R.flags &&& 2048#64 == 0#64) = true := by simpa using off
    simp only [test, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; rw [ite_eq_left off]; decide, regs, rfl⟩
  · have test : (R.flags &&& 2048#64 == 0#64) = false := by simpa using off
    simp only [test, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; rw [ite_eq_right off]; decide, regs, rfl⟩

/-- Without both flags nothing is left to test. -/
theorem plainTest (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.ruled r)
    (hash : readLE m (R.sp + 8#64) 8 = 0#64) (clean : R.flags &&& 256#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 666, r, m⟩ fun t =>
      t.pc = verifyEntry + 988 ∧ Regs R.ended t.regs ∧ t.mem = m := by
  have r2 := (mainRegs (ruledRegs hold)).1
  have r9 : r 9 = R.flags := (mainRegs (ruledRegs hold)).2.2.2.2.2.2.2.2.1
  refine enterPiece .tests 56 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, hash, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  rv_steps 1 code ex room [r9, clean, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, endRegs (headRegs hold) (by simp [put_apply])
    (by simp [put_apply]), rfl⟩

/-- The first call has succeeded, and the flag for a script hash is off. -/
theorem firstPlain (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.main r)
    (value : r 10 = 1) (off : R.flags &&& 1#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 224, r, m⟩ fun t =>
      t.pc = verifyEntry + 254 ∧ Regs R.main t.regs ∧ t.mem = storeLE 8 m (R.sp + 8#64) 0 := by
  obtain ⟨r2, -, -, -, -, -, -, -, r9, -⟩ := mainRegs hold
  have one : r 10 = 1#64 := value
  have some : (1#64 == 0#64) = false := by decide
  refine enterPiece .start 224 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [one, some, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, r9, off]
  rv_steps 1 code ex room [beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by rv_kept), rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
