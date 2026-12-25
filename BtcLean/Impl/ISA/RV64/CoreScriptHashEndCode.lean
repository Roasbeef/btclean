import BtcLean.Impl.ISA.RV64.CoreScriptHashPushCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashThirdCode

/-!
  # The steps after the redeem script on RV64

  Once the redeem script has run, VerifyScript releases its block and
  leaves through one of the common exits.

  Checked claims:
  * free gets the block of a long redeem script. A short one has no block.
  * A false top element and an unexpected witness set the reference status.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {x y z a b c v dst : Word} {l : Nat}

/-- Show that a step keeps the registers around the redeem script. -/
local macro "end_kept" : tactic => `(tactic| simp [VerifyCall.tried, VerifyCall.held,
  VerifyCall.live, put_apply])

/-- The registers once the flag for a clean stack has been tested. -/
def VerifyCall.ended (R : VerifyCall) : List (Nat × Word) := R.held ++ [(9, 0), (21, 1)]

/-- The size word of a short script is at most 28. -/
private theorem heldTest (small : l ≤ 520) :
    (heldSize l).toNat = (if l ≤ 28 then l else l + 29) := by
  unfold heldSize
  split <;> exact X86.Counts.value (by omega)

/-- The size word is a small number. -/
theorem heldSigned (small : l ≤ 520) :
    BitVec.signExtend 64 (BitVec.truncate 32 (heldSize l)) = heldSize l := by
  unfold heldSize
  split <;> exact X86.Counts.signed (by omega)

/-- The two tests of the size word. -/
theorem sizeTests (small : l ≤ 520) : decide ((heldSize l).toNat ≤ 28) = decide (l ≤ 28) ∧
    decide (28 < (heldSize l).toNat) = decide (¬l ≤ 28) := by
  rw [heldTest small]
  constructor <;> refine decide_eq_decide.mpr ?_ <;> split <;> omega

/-- The redeem script has failed. -/
theorem thirdFailed (linked : Linked p m) (hold : Regs (R.tried x y z) r) (value : r 10 = 0) :
    CheckedArrives p ⟨verifyEntry + 1476, r, m⟩ fun t =>
      t.pc = verifyEntry + 1608 ∧ Regs (R.tried x y z) t.regs ∧ t.mem = m := by
  refine enterPiece .redeem 428 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [value, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by end_kept), rfl⟩

/-- The redeem script has run without an error. -/
theorem thirdPassed (linked : Linked p m) (hold : Regs (R.tried x y z) r) (value : r 10 = 1) :
    CheckedArrives p ⟨verifyEntry + 1476, r, m⟩ fun t =>
      t.pc = verifyEntry + 1478 ∧ Regs (R.tried x y z) t.regs ∧ t.mem = m := by
  have one : r 10 = 1#64 := value
  have some : (1#64 == 0#64) = false := by decide
  refine enterPiece .redeem 428 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [one, some, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by end_kept), rfl⟩

/-- The status after a false top element. -/
theorem secondFalse (linked : Linked p m) (hold : Regs (R.tried x y z) r) (some : R.err ≠ 0)
    (own : DataAccess p.writable R.err 4) :
    CheckedArrives p ⟨verifyEntry + 1602, r, m⟩ fun t =>
      t.pc = verifyEntry + 1608 ∧ Regs (R.tried x y z) t.regs ∧
      t.mem = storeLE 4 m R.err 2#64 := by
  obtain ⟨-, -, -, -, r8, -⟩ := triedRegs hold
  have present : (R.err == 0#64) = false := by simpa using some
  refine enterPiece .redeem 554 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r8, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r8] 560
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by end_kept), rfl⟩

/-- After a failure the block of a long redeem script goes back. -/
theorem failedSize (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (small : l ≤ 520)
    (size : readLE m (R.sp + 180#64) 4 = heldSize l)
    (block : ¬l ≤ 28 → readLE m (R.sp + 152#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 1608, r, m⟩ fun t =>
      Regs (R.tried x y z) t.regs ∧ t.mem = m ∧
      if l ≤ 28 then t.pc = verifyEntry + 932
      else t.pc = (HeapService.free).base ∧ t.regs 1 = verifyEntry + 1626 ∧ t.regs 10 = dst := by
  have r2 := (triedRegs hold).1
  refine enterPiece .redeem 560 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, size, heldSigned small, (sizeTests small).1]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by end_kept), rfl, by dsimp only; decide⟩
  · have block := block short
    simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, block]
    exact ⟨_, .refl, keepRegs hold (by end_kept), rfl, by dsimp only [HeapService.base]; decide,
      rfl, rfl⟩

/-- The two ways join. -/
theorem failedJoin (linked : Linked p m) (hold : Regs (R.tried x y z) r) :
    CheckedArrives p ⟨verifyEntry + 1626, r, m⟩ fun t =>
      t.pc = verifyEntry + 932 ∧ Regs (R.tried x y z) t.regs ∧ t.mem = m := by
  refine enterPiece .redeem 578 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by end_kept), rfl⟩

/-- The verdict is false. -/
theorem failedVerdict (linked : Linked p m) (hold : Regs (R.tried x y z) r) :
    CheckedArrives p ⟨verifyEntry + 932, r, m⟩ fun t =>
      t.pc = verifyEntry + 934 ∧ Regs (R.closing x y z 0) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, -, -, -, -, r23, r22, r27⟩ := triedRegs hold
  refine enterPiece .tests 322 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [] 324
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r2, r23, r22, r27], rfl⟩

/-- There is no witness program to release. -/
theorem closeProgram (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.closing a b c v) r) (none : readLE m (R.sp + 104#64) 8 = 0) :
    CheckedArrives p ⟨verifyEntry + 934, r, m⟩ fun t =>
      t.pc = verifyEntry + 380 ∧ Regs (R.leaving a b c v) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r23, r22, r27, r21⟩ : r 2 = R.sp ∧ r 3 = R.g 3 ∧
      r 4 = R.g 4 ∧ r 24 = R.cell ∧ r 8 = R.err ∧ r 18 = R.witness ∧ r 19 = R.sig ∧
      r 20 = R.checker ∧ r 23 = a ∧ r 22 = b ∧ r 27 = c ∧ r 21 = v := by
    simpa [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live] using hold
  refine enterPiece .tests 324 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, none, beq_self_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r23, r27]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.leaving, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r2, r23, r22, r21, BitVec.sub_eq_add_neg], rfl⟩

/-- After success the witness flag is tested first. -/
theorem acceptedFlag (linked : Linked p m) (hold : Regs (R.tried x y z) r) :
    CheckedArrives p ⟨verifyEntry + 1544, r, m⟩ fun t =>
      t.pc = verifyEntry + (if witnessFlag R.flags = 0 then 1548 else 1640) ∧
      Regs (R.tried x y z) t.regs ∧ t.mem = m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, r25, -⟩ := triedRegs hold
  refine enterPiece .redeem 496 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r25, bne]
  by_cases off : witnessFlag R.flags = 0#64
  · have test : (R.flags &&& 2048#64 == 0#64) = true := by simpa using off
    simp only [test, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; rw [ite_eq_left off]; decide, hold, rfl⟩
  · have test : (R.flags &&& 2048#64 == 0#64) = false := by simpa using off
    simp only [test, Bool.not_false, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; rw [ite_eq_right off]; decide, hold, rfl⟩

/-- Without the clean-stack flag the block of a long redeem script goes back
and the success exit follows. -/
theorem acceptedSize (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (small : l ≤ 520) (clean : R.flags &&& 256#64 = 0)
    (size : readLE m (R.sp + 180#64) 4 = heldSize l)
    (block : ¬l ≤ 28 → readLE m (R.sp + 152#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 1548, r, m⟩ fun t =>
      Regs R.ended t.regs ∧ t.mem = m ∧
      if l ≤ 28 then t.pc = verifyEntry + 988
      else t.pc = (HeapService.free).base ∧ t.regs 1 = verifyEntry + 984 ∧ t.regs 10 = dst := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, -, r21, -⟩ := triedRegs hold
  have clean' : R.flags &&& 256#64 = 0#64 := clean
  have whole := linked
  refine enterPiece .redeem 500 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, size, heldSigned small, (sizeTests small).2]
  by_cases short : l ≤ 28
  · simp only [short, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r9, clean', beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by
      simp [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live, put_apply, r2, r3, r4, r24,
        r8, r18, r19, r20, r21], rfl, by dsimp only; decide⟩
  · have block := block short
    simp only [short, not_false_eq_true, decide_true, ↓reduceIte]
    refine enterPiece .tests 360 whole (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room [r2, block, r9, clean']
    exact ⟨_, .refl, by
      simp [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live, put_apply, r2, r3, r4, r24,
        r8, r18, r19, r20, r21], rfl, by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The two ways join. -/
theorem acceptedJoin (linked : Linked p m) (hold : Regs R.ended r) :
    CheckedArrives p ⟨verifyEntry + 984, r, m⟩ fun t =>
      t.pc = verifyEntry + 988 ∧ Regs R.ended t.regs ∧ t.mem = m := by
  have r9 : r 9 = 0#64 := hold (9, 0) (by simp [VerifyCall.ended])
  refine enterPiece .tests 374 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, hold, rfl⟩

/-- The registers one by one. -/
theorem endedRegs (h : Regs R.ended r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧ r 4 = R.g 4 ∧ r 24 = R.cell ∧
    r 8 = R.err ∧ r 18 = R.witness ∧ r 19 = R.sig ∧ r 20 = R.checker ∧ r 9 = 0 ∧ r 21 = 1 := by
  simpa [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live] using h

/-- The verdict is true. -/
theorem acceptedVerdict (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ended r) (some : R.err ≠ 0) (own : DataAccess p.writable R.err 4)
    (copy : Bounds m R.sp 80#64 a b c) :
    CheckedArrives p ⟨verifyEntry + 988, r, m⟩ fun t =>
      t.pc = verifyEntry + 934 ∧ Regs (R.closing a b c 1) t.regs ∧
      t.mem = storeLE 4 m R.err 0#64 := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, r21⟩ := endedRegs hold
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  have present : (R.err == 0#64) = false := by simpa using some
  refine enterPiece .tests 378 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, c0, c1, c2, r8, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex room [r8]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r2, r21], rfl⟩

/-- With the witness flag the redeem script is tested for a witness program. -/
theorem heldCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (object : readLE m (R.sp + 8#64) 8 = R.sp + 152#64) :
    CheckedArrives p ⟨verifyEntry + 1640, r, m⟩ fun t =>
      t.pc = programEntry ∧ t.regs 1 = verifyEntry + 1654 ∧ Regs (R.tried x y z) t.regs ∧
      t.regs 10 = R.sp + 152#64 ∧ t.regs 11 = R.sp + 52#64 ∧ t.regs 12 = R.sp + 104#64 ∧
      t.mem = storeLE 8 m R.sp (R.sp + 104#64) := by
  have r2 := (triedRegs hold).1
  refine enterPiece .redeem 592 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex room [r2, object]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by end_kept), rfl, rfl, rfl, rfl⟩

/-- It is not one, and the block of a long redeem script goes back. -/
theorem heldReturn (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.tried x y z) r) (value : r 10 = 0) (small : l ≤ 520)
    (size : readLE m (R.sp + 180#64) 4 = heldSize l)
    (block : ¬l ≤ 28 → readLE m (R.sp + 152#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 1654, r, m⟩ fun t =>
      Regs (R.tried x y z) t.regs ∧ t.mem = m ∧
      if l ≤ 28 then t.pc = verifyEntry + 2026
      else t.pc = (HeapService.free).base ∧ t.regs 1 = verifyEntry + 2026 ∧ t.regs 10 = dst := by
  have r2 := (triedRegs hold).1
  have whole := linked
  refine enterPiece .redeem 606 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, size, heldSigned small, value, beq_self_eq_true, ↓reduceIte]
  refine enterPiece .last 0 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [(sizeTests small).1]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by end_kept), rfl, by dsimp only; decide⟩
  · have block := block short
    simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, block]
    exact ⟨_, .refl, keepRegs hold (by end_kept), rfl, by dsimp only [HeapService.base]; decide,
      rfl, rfl⟩

/-- Without the clean-stack flag the test of the witness follows. -/
theorem heldExit (linked : Linked p m) (hold : Regs (R.tried x y z) r)
    (clean : R.flags &&& 256#64 = 0) :
    CheckedArrives p ⟨verifyEntry + 2026, r, m⟩ fun t =>
      t.pc = verifyEntry + 902 ∧ Regs R.ended t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, -, r21, -⟩ := triedRegs hold
  have clean' : R.flags &&& 256#64 = 0#64 := clean
  refine enterPiece .last 16 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9, clean', bne, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live, put_apply, r2, r3, r4, r24,
      r8, r18, r19, r20, r21], rfl⟩

/-- A witness that no program uses sets the status. -/
theorem witnessTest {s e : Word} (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs R.ended r) (some : R.err ≠ 0) (own : DataAccess p.writable R.err 4)
    (plain : readLE m (R.sp + 16#64) 8 = 0) (read : Span p.readable R.witness 16)
    (even : R.witness.toNat % 8 = 0) (first : readLE m R.witness 8 = s)
    (last : readLE m (R.witness + 8#64) 8 = e) (copy : Bounds m R.sp 80#64 a b c) :
    CheckedArrives p ⟨verifyEntry + 902, r, m⟩ fun t =>
      if e = s then t.pc = verifyEntry + 988 ∧ Regs R.ended t.regs ∧ t.mem = m
      else t.pc = verifyEntry + 934 ∧ Regs (R.closing a b c 0) t.regs ∧
        t.mem = storeLE 4 m R.err 42#64 := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, r21⟩ := endedRegs hold
  obtain ⟨c0, c1, c2⟩ := copy
  simp only [BitVec.reduceAdd] at c1 c2
  have present : (R.err == 0#64) = false := by simpa using some
  have w0 := first_access read even 8 (by decide) (by decide)
  have w8 := field_access read even 8#64 8 (by decide) (by decide)
  refine enterPiece .tests 292 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, plain, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  rv_steps 1 code ex room [r18, first, last]
  by_cases same : e = s
  · simp only [same, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, by
      simp [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live, put_apply, r2, r3, r4, r24,
        r8, r18, r19, r20, r9, r21], rfl⟩
  · have test : (s == e) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
    simp only [same, test, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, c0, c1, c2, r8, present, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r8]
    rv_steps 1 code ex room [] 324
    exact ⟨_, .refl, by dsimp only; decide, by
      simp [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24,
        r8, r18, r19, r20, r2], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
