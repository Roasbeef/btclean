import BtcLean.Impl.ISA.RV64.CoreScriptHashLockCode

/-!
  # The code around the tests of the locking script on RV64

  After a true top element VerifyScript asks if the locking script is a
  witness program or a script hash.

  Checked claims:
  * The calls have the locking script as their argument, and the results
    lead to the script hash rule.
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

/-- The witness flag of the verification flags. -/
abbrev witnessFlag (flags : Word) : Word := flags &&& 2048#64

/-- The entry of the test for a witness program. -/
abbrev programEntry : Word := coreRV64IsWitnessProgramBase

/-- The entry of the test for a script hash. -/
abbrev hashEntry : Word := coreRV64IsPayToScriptHashBase

/-- The registers during these tests. -/
def VerifyCall.ruled (R : VerifyCall) : List (Nat × Word) :=
  R.tested ++ [(25, witnessFlag R.flags)]

/-- The registers of the body. -/
theorem ruledRegs (h : Regs R.ruled r) : Regs R.main r := headRegs (headRegs h)

/-- Every callee keeps them. -/
theorem ruledOwn : ∀ v ∈ R.ruled, v.1 ∈ CoreSha.saved ∨ v = (2, R.sp) := by
  simp [VerifyCall.ruled, VerifyCall.tested, VerifyCall.main, VerifyCall.early, VerifyCall.held,
    VerifyCall.live, CoreSha.saved]

/-- Show that a step keeps these registers. -/
local macro "rule_kept" : tactic => `(tactic| simp [VerifyCall.ruled, VerifyCall.tested,
  VerifyCall.main, VerifyCall.early, VerifyCall.held, VerifyCall.live, put_apply])

/-- The test of a result that is one. -/
theorem oneTest : (1#64 != 0#64) = true := by decide

/-- The witness program is cleared and the witness flag is tested. -/
theorem testStart (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.tested r) :
    CheckedArrives p ⟨verifyEntry + 646, r, m⟩ fun t =>
      t.pc = verifyEntry + (if witnessFlag R.flags = 0 then 666 else 1048) ∧ Regs R.ruled t.regs ∧
      Changes (spots R.sp [(104#64, 24)]) m t.mem ∧ Cells t.mem R.sp [(104#64, 8, 0)] := by
  obtain ⟨r2, -, -, -, -, -, -, -, r9, -⟩ := mainRegs (headRegs hold)
  refine enterPiece .tests 36 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex room [r2]
  rv_steps 1 code ex room [r9, bne]
  have cells : Cells (storeLE 8 (storeLE 8 (storeLE 8 m (R.sp + 104#64) 0#64) (R.sp + 112#64) 0#64)
      (R.sp + 120#64) 0#64) R.sp [(104#64, 8, 0)] := by
    simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    rv_norm [and_self]
  have regs := joinRegs (more := [(25, witnessFlag R.flags)]) (keepRegs hold (t := put (put (put r
    25 4096#64) 25 2048#64) 25 (R.flags &&& 2048#64)) (by rule_kept)) (by simp [Regs, put_apply])
  by_cases off : witnessFlag R.flags = 0#64
  · have test : (R.flags &&& 2048#64 == 0#64) = true := by simpa using off
    simp only [test, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; rw [ite_eq_left off]; decide, regs, by rv_spots, cells⟩
  · have test : (R.flags &&& 2048#64 == 0#64) = false := by simpa using off
    simp only [test, Bool.not_false, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; rw [ite_eq_right off]; decide, regs, by rv_spots, cells⟩

/-- Without the witness flag there was no witness program. -/
theorem testPlain (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.ruled r)
    (hash : readLE m (R.sp + 8#64) 8 = 1#64) :
    CheckedArrives p ⟨verifyEntry + 666, r, m⟩ fun t =>
      t.pc = verifyEntry + 878 ∧ Regs R.ruled t.regs ∧ t.mem = storeLE 8 m (R.sp + 16#64) 0 := by
  have r2 := (mainRegs (ruledRegs hold)).1
  refine enterPiece .tests 56 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, hash, oneTest, ↓reduceIte]
  rv_steps 1 code ex room [r2] 268
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by rule_kept), rfl⟩

/-- The call that tests for a witness program. -/
theorem programCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.ruled r) :
    CheckedArrives p ⟨verifyEntry + 1048, r, m⟩ fun t =>
      t.pc = programEntry ∧ t.regs 1 = verifyEntry + 1062 ∧ Regs R.ruled t.regs ∧
      t.regs 10 = R.lock ∧ t.mem = storeLE 8 m R.sp (R.sp + 104#64) := by
  obtain ⟨r2, -, -, -, -, -, -, -, -, r23, -⟩ := mainRegs (ruledRegs hold)
  refine enterPiece .redeem 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, r23]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by rule_kept), rfl, rfl⟩

/-- The locking script is not a witness program. -/
theorem programReturn (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ruled r) (value : r 10 = 0) (hash : readLE m (R.sp + 8#64) 8 = 1#64) :
    CheckedArrives p ⟨verifyEntry + 1062, r, m⟩ fun t =>
      t.pc = verifyEntry + 878 ∧ Regs R.ruled t.regs ∧ t.mem = storeLE 8 m (R.sp + 16#64) 0 := by
  have r2 := (mainRegs (ruledRegs hold)).1
  refine enterPiece .redeem 14 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, value, beq_self_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, hash, oneTest, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by rule_kept), rfl⟩

/-- The call that tests for a script hash. -/
theorem hashCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp) (hold : Regs R.ruled r) :
    CheckedArrives p ⟨verifyEntry + 878, r, m⟩ fun t =>
      t.pc = hashEntry ∧ t.regs 1 = verifyEntry + 888 ∧ Regs R.ruled t.regs ∧
      t.regs 10 = R.lock ∧ t.mem = storeLE 8 m R.sp (R.sp + 104#64) := by
  obtain ⟨r2, -, -, -, -, -, -, -, -, r23, -⟩ := mainRegs (ruledRegs hold)
  refine enterPiece .tests 268 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, r23]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by rule_kept), rfl, rfl⟩

/-- The locking script is a script hash. -/
theorem hashReturn (linked : Linked p m) (hold : Regs R.ruled r) (value : r 10 = 1#64) :
    CheckedArrives p ⟨verifyEntry + 888, r, m⟩ fun t =>
      t.pc = verifyEntry + 1162 ∧ Regs R.ruled t.regs ∧ t.mem = m := by
  refine enterPiece .tests 278 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [value, oneTest, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by rule_kept), rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
