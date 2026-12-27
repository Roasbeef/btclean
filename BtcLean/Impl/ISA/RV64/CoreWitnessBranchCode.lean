import BtcLean.Impl.ISA.RV64.CoreProgramPieces
import BtcLean.Impl.ISA.RV64.CoreScriptHashEndCode
import BtcLean.Impl.ISA.RV64.CoreStackResizeCode

/-!
  # The witness branch in the code of VerifyScript on RV64

  If the locking script is a witness program, the unlocking script must be
  empty. VerifyScript then runs the program, keeps one element of the stack
  and goes on with the tests after the scripts.

  Checked claims:
  * The arguments of VerifyWitnessProgram and of the resize are in place.
  * Both failures lead to the common exit with the result false.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {a b c v new size : Word} {n l version : Nat}

/-- Show that a step keeps the registers of the tests. -/
local macro "rule_kept" : tactic => `(tactic| simp [VerifyCall.ruled, VerifyCall.tested,
  VerifyCall.main, VerifyCall.early, VerifyCall.held, VerifyCall.live, put_apply])

/-- The size field of a script of `n` bytes. -/
def SizeField (n : Nat) (size : Word) : Prop := (size = word n ∧ n ≤ 28) ∨ size = word (n + 29)

/-- The registers during the tests one by one. -/
theorem ruledAll (h : Regs R.ruled r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧ r 4 = R.g 4 ∧
    r 24 = R.cell ∧ r 8 = R.err ∧ r 18 = R.witness ∧ r 19 = R.sig ∧ r 20 = R.checker ∧
    r 9 = R.flags ∧ r 23 = R.lock ∧ r 26 = R.sp + 56#64 ∧ r 21 = 1 ∧
    r 25 = witnessFlag R.flags := by
  simpa [Regs, VerifyCall.ruled, VerifyCall.tested, VerifyCall.main, VerifyCall.early,
    VerifyCall.held, VerifyCall.live] using h

/-- There is a witness program. The size of the unlocking script is tested. -/
theorem programFound (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ruled r) (value : r 10 = 1#64)
    (read : DataAccess p.readable (R.sig + 28#64) 4)
    (away : Apart (R.sp + 16#64, 8) (R.sig + 28#64, 4))
    (field : readLE m (R.sig + 28#64) 4 = size) (kind : SizeField n size) (small : n ≤ 1048576) :
    CheckedArrives p ⟨verifyEntry + 1062, r, m⟩ fun t =>
      t.pc = verifyEntry + (if n = 0 then 1196 else 1080) ∧ Regs R.ruled t.regs ∧
      t.mem = storeLE 8 m (R.sp + 16#64) 1#64 := by
  obtain ⟨r2, -, -, -, -, -, r19, -⟩ := ruledAll hold
  have field' : readLE (storeLE 8 m (R.sp + 16#64) 1#64) (R.sig + 28#64) 4 = size :=
    (away.reads.read_store _ _).trans field
  have some : (1#64 == 0#64) = false := by decide
  have none : (word n == 0#64) = decide (n = 0) :=
    X86.Counts.same (k := 0) (by omega) (by decide)
  have low := X86.Counts.signed (n := n) (by omega)
  refine enterPiece .redeem 14 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, value, some, Bool.false_eq_true, ↓reduceIte]
  rcases kind with ⟨rfl, inline⟩ | rfl
  · rv_steps 1 code ex room [r19, field', low, X86.Counts.value (show n < 2 ^ 64 by omega), inline,
      decide_true, ↓reduceIte]
    rv_steps 1 code ex room [none]
    refine ⟨_, .refl, ?_, keepRegs hold (by rule_kept), rfl⟩
    by_cases empty : n = 0 <;> simp only [empty, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte] <;> decide
  · rv_steps 1 code ex room [r19, field', X86.Counts.signed (n := n + 29) (by omega),
      X86.Counts.value (show n + 29 < 2 ^ 64 by omega), show ¬ n + 29 ≤ 28 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [X86.Counts.unbias, low, none]
    refine ⟨_, .refl, ?_, keepRegs hold (by rule_kept), rfl⟩
    by_cases empty : n = 0 <;> simp only [empty, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte] <;> decide

/-- The unlocking script is not empty. -/
theorem malleatedExit (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ruled r) (some : R.err ≠ 0) (own : DataAccess p.writable R.err 4)
    (copy : Bounds m R.sp 80#64 a b c) :
    CheckedArrives p ⟨verifyEntry + 1080, r, m⟩ fun t =>
      t.pc = verifyEntry + 934 ∧ Regs (R.closing a b c 0) t.regs ∧
      t.mem = storeLE 4 m R.err 40#64 := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, -⟩ := ruledAll hold
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  have present : (R.err == 0#64) = false := by simpa using some
  have whole := linked.changes (rs := [(R.err, 4)]) (heap := storeLE 4 m R.err 40#64)
    storeLE_changes (List.forall_mem_singleton.mpr own.2)
  refine enterPiece .redeem 32 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r8, c0, c1, c2, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r8]
  rv_steps 1 code ex room []
  refine enterPiece .tests 322 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [] 324
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r2], rfl⟩

/-- The call of VerifyWitnessProgram. -/
theorem witnessCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ruled r) (field : readLE m (R.sp + 52#64) 4 = word version)
    (few : version < 2 ^ 31)
    (place : readLE m R.sp 8 = R.sp + 104#64) :
    CheckedArrives p ⟨verifyEntry + 1196, r, m⟩ fun t =>
      t.pc = CoreWitness.programEntry ∧ t.regs 1 = verifyEntry + 1214 ∧ Regs R.ruled t.regs ∧
      t.regs 10 = R.witness ∧ t.regs 11 = word version ∧ t.regs 12 = R.sp + 104#64 ∧
      t.regs 13 = R.flags ∧ t.regs 14 = R.checker ∧ t.regs 15 = R.err ∧ t.regs 16 = 0 ∧
      t.mem = m := by
  obtain ⟨r2, -, -, -, r8, r18, -, r20, r9, -⟩ := ruledAll hold
  have sign := X86.Counts.signed (n := version) few
  refine enterPiece .redeem 148 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r8, r9, r18, r20, field, sign, place]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by rule_kept), rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- The witness program has failed. The status is set. -/
theorem witnessFailed (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ruled r) (value : r 10 = 0#64) (copy : Bounds m R.sp 80#64 a b c) :
    CheckedArrives p ⟨verifyEntry + 1214, r, m⟩ fun t =>
      t.pc = verifyEntry + 934 ∧ Regs (R.closing a b c 0) t.regs ∧
      t.mem = storeLE 8 m (R.sp + 16#64) 0 := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, -⟩ := ruledAll hold
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  refine enterPiece .redeem 166 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, value, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  rv_steps 1 code ex room [r2, c0, c1, c2]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r2], rfl⟩

/-- The witness program has succeeded, and the stack is cut to one element. -/
theorem witnessPassed (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ruled r) (value : r 10 = 1#64) :
    CheckedArrives p ⟨verifyEntry + 1214, r, m⟩ fun t =>
      t.pc = CoreWitness.resizeEntry ∧ t.regs 1 = verifyEntry + 1112 ∧ Regs R.ruled t.regs ∧
      t.regs 10 = R.sp + 56#64 ∧ t.regs 11 = 1 ∧ t.mem = storeLE 8 m (R.sp + 16#64) 1 := by
  obtain ⟨r2, -, -, -, -, -, -, -, -, -, r26, -⟩ := ruledAll hold
  refine enterPiece .redeem 166 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, value, oneTest, ↓reduceIte]
  rv_steps 1 code ex room [r26]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by rule_kept), rfl, rfl, rfl⟩

/-- After it the test for a script hash follows. -/
theorem resizeReturn (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ruled r) (hash : readLE m (R.sp + 8#64) 8 = 1#64) :
    CheckedArrives p ⟨verifyEntry + 1112, r, m⟩ fun t =>
      t.pc = verifyEntry + 878 ∧ Regs R.ruled t.regs ∧ t.mem = m := by
  have r2 := (ruledAll hold).1
  refine enterPiece .redeem 64 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, hash, oneTest, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by rule_kept), rfl⟩

/-- The locking script is not a script hash, and there was a witness program.
The witness is not tested again. -/
theorem hashMiss (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ruled r) (value : r 10 = 0#64) (clean : R.flags &&& 256#64 = 0)
    (on : witnessFlag R.flags ≠ 0) (had : readLE m (R.sp + 16#64) 8 = 1#64) :
    CheckedArrives p ⟨verifyEntry + 888, r, m⟩ fun t =>
      t.pc = verifyEntry + 988 ∧ Regs R.ended t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, -, -, r21, r25⟩ := ruledAll hold
  have clean' : R.flags &&& 256#64 = 0#64 := clean
  have test : (R.flags &&& 2048#64 == 0#64) = false := by simpa using on
  refine enterPiece .tests 278 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [value, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  rv_steps 1 code ex room [r9, clean', bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  rv_steps 1 code ex room [r25, test, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, had, oneTest, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live, put_apply, r2, r3, r4, r24,
      r8, r18, r19, r20, r21], rfl⟩

/-- The common exit gives the witness program back. -/
theorem programFree (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.closing a b c v) r) (some : new ≠ 0)
    (first : readLE m (R.sp + 104#64) 8 = new)
    (stop : readLE m (R.sp + 120#64) 8 = new + word l) :
    CheckedArrives p ⟨verifyEntry + 934, r, m⟩ fun t =>
      t.pc = (HeapService.delete).base ∧ t.regs 1 = verifyEntry + 950 ∧
      Regs (R.closing a b c v) t.regs ∧ t.regs 10 = new ∧ t.regs 11 = word l ∧ t.mem = m := by
  have r2 : r 2 = R.sp := hold (2, _) (by simp [VerifyCall.closing, VerifyCall.held,
    VerifyCall.live])
  have test : (new == 0#64) = false := by simpa using some
  refine enterPiece .tests 324 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, first, test, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, stop, X86.Counts.distance]
  exact ⟨_, .refl, by dsimp only [HeapService.base]; decide, rfl, keepRegs hold (by
    simp [VerifyCall.closing, VerifyCall.held, VerifyCall.live, put_apply]), rfl, rfl, rfl⟩

/-- The bounds of the copy are ready for the last part. -/
theorem commonLast (linked : Linked p m) (hold : Regs (R.closing a b c v) r) :
    CheckedArrives p ⟨verifyEntry + 950, r, m⟩ fun t =>
      t.pc = verifyEntry + 380 ∧ Regs (R.leaving a b c v) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r23, r22, r27, r21⟩ : r 2 = R.sp ∧ r 3 = R.g 3 ∧
      r 4 = R.g 4 ∧ r 24 = R.cell ∧ r 8 = R.err ∧ r 18 = R.witness ∧ r 19 = R.sig ∧
      r 20 = R.checker ∧ r 23 = a ∧ r 22 = b ∧ r 27 = c ∧ r 21 = v := by
    simpa [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live] using hold
  refine enterPiece .tests 340 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r23, r27]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.leaving, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r2, r23, r22, r21, BitVec.sub_eq_add_neg], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
