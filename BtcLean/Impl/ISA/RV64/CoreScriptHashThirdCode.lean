import BtcLean.Impl.ISA.RV64.CoreScriptHashRedeemCode

/-!
  # The third EvalScript call on RV64

  VerifyScript removes the redeem script from the stack and runs it on the
  rest.

  Checked claims:
  * The block of the top element goes back.
  * The arguments of the call are the stack, the script object, the flags
    and the checker.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs evalEntry)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {x y z top a b : Word}

/-- Show that a step keeps the registers around the redeem script. -/
local macro "third_kept" : tactic => `(tactic| simp [VerifyCall.tried, VerifyCall.held,
  VerifyCall.live, put_apply])

/-- The end of the stack moves down by one header. -/
theorem popTop (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (r13 : r 13 = top)
    (read : Span p.readable (top + 18446744073709551592#64) 24)
    (even : (top + 18446744073709551592#64).toNat % 8 = 0)
    (first : readLE m (top + 18446744073709551592#64) 8 = a)
    (stop : readLE m (top + 18446744073709551608#64) 8 = b)
    (away : DisjointRead (R.sp + 64#64) 8 (top + 18446744073709551608#64) 8) :
    CheckedArrives p ⟨verifyEntry + 1366, r, m⟩ fun t =>
      Regs (R.tried x y z) t.regs ∧
      t.mem = storeLE 8 m (R.sp + 64#64) (top + 18446744073709551592#64) ∧
      if a = 0 then t.pc = verifyEntry + 1392
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = verifyEntry + 1392 ∧ t.regs 10 = a ∧
        t.regs 11 = b - a := by
  have r2 := (triedRegs hold).1
  have r0 := first_access read even 8 (by decide) (by decide)
  have r16 := field_access read even 16#64 8 (by decide) (by decide)
  rw [BitVec.add_assoc, show (18446744073709551592#64 : Word) + 16#64 = 18446744073709551608#64 by
    decide] at r16
  have stop' : readLE (storeLE 8 m (R.sp + 64#64) (top + 18446744073709551592#64))
      (top + 18446744073709551608#64) 8 = b :=
    (storeLE_changes.read (Clear.single away)).trans stop
  refine enterPiece .redeem 318 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r13, first]
  rv_steps 1 code ex room [r2, r13, first]
  by_cases null : a = 0#64
  · simp only [null, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by third_kept), rfl, by dsimp only; decide⟩
  · have test : (a == 0#64) = false := beq_eq_false_iff_ne.mpr null
    simp only [test, null, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r13, stop']
    exact ⟨_, .refl, keepRegs hold (by third_kept), rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl, by simp [put_apply]⟩

/-- The first part of the execution data is cleared. -/
theorem thirdFirst (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) :
    CheckedArrives p ⟨verifyEntry + 1392, r, m⟩ fun t =>
      Regs (R.tried x y z) t.regs ∧ t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = verifyEntry + 1414 ∧
      t.regs 10 = R.sp + 473#64 ∧ t.regs 12 = word 32 ∧
      Changes (spots R.sp [(472#64, 128)]) m t.mem := by
  have r2 := (triedRegs hold).1
  refine enterPiece .redeem 344 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2]
  exact ⟨_, .refl, keepRegs hold (by third_kept), by dsimp only; decide, rfl, rfl, rfl,
    by rv_spots⟩

/-- The second part is cleared, and the pointer to the object is stored. -/
theorem thirdSecond (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) :
    CheckedArrives p ⟨verifyEntry + 1414, r, m⟩ fun t =>
      Regs (R.tried x y z) t.regs ∧ t.pc = coreRV64MemsetPLTBase ∧ t.regs 1 = verifyEntry + 1444 ∧
      t.regs 10 = R.sp + 514#64 ∧ t.regs 12 = word 32 ∧
      Changes (spots R.sp [(8#64, 8), (472#64, 128)]) m t.mem ∧
      readLE t.mem (R.sp + 8#64) 8 = R.sp + 152#64 := by
  have r2 := (triedRegs hold).1
  refine enterPiece .redeem 366 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2]
  exact ⟨_, .refl, keepRegs hold (by third_kept), by dsimp only; decide, rfl, rfl, rfl,
    by rv_spots, by rv_norm [and_self]⟩

/-- The arguments of the third call are ready. -/
theorem thirdCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (object : readLE m (R.sp + 8#64) 8 = R.sp + 152#64) :
    CheckedArrives p ⟨verifyEntry + 1444, r, m⟩ fun t =>
      Regs (R.tried x y z) t.regs ∧ t.pc = evalEntry ∧ t.regs 1 = verifyEntry + 1476 ∧
      Regs (callRegs R (R.sp + 152#64) (R.sp + 472#64)) t.regs ∧
      Changes (spots R.sp [(0#64, 8), (472#64, 128)]) m t.mem := by
  obtain ⟨r2, -, -, -, r8, r18, r19, r20, r9, r26, -⟩ := triedRegs hold
  refine enterPiece .redeem 396 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r26, r8, r9, r20, object]
  exact ⟨_, .refl, keepRegs hold (by third_kept), by dsimp only; decide, rfl,
    by simp [Regs, callRegs, put_apply], by rv_spots⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
