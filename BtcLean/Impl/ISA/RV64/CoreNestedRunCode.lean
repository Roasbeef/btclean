import BtcLean.Impl.ISA.RV64.CoreNestedCode
import BtcLean.Impl.ISA.RV64.CoreWitnessBranchCode

/-!
  # The end of the nested branch on RV64

  After the comparison VerifyScript releases the push and the redeem script.
  If the unlocking script was the push, the witness program runs in between.

  Checked claims:
  * free gets the block of a long script. A short one has no block.
  * Another unlocking script sets the status for a nested mismatch.
  * VerifyWitnessProgram gets the witness, the program and the flags.
  * The verdict is true if the program succeeds, and false in the other cases.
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
  {x y z dst ptr size : Word} {n l cap version : Nat}

/-- The size field of a script object with `n` bytes. The capacity `cap` is zero
for an inline script. -/
def FieldSize (size : Word) (n cap : Nat) : Prop :=
  (size = word n ∧ n ≤ 28 ∧ cap = 0) ∨ (size = word (n + 29) ∧ cap ≠ 0)

/-- The field is a small number, and it is at most 28 for an inline script. -/
private theorem fieldTest (kind : FieldSize size n cap) (small : n ≤ 10000) :
    BitVec.signExtend 64 (BitVec.truncate 32 size) = size ∧
      decide (size.toNat ≤ 28) = decide (cap = 0) ∧
      decide (28 < size.toNat) = decide (cap ≠ 0) := by
  rcases kind with ⟨rfl, inline, none⟩ | ⟨rfl, some⟩
  · refine ⟨X86.Counts.signed (by omega), ?_, ?_⟩ <;> rw [X86.Counts.value (by omega)] <;>
      simp [none, inline]
  · refine ⟨X86.Counts.signed (by omega), ?_, ?_⟩ <;> rw [X86.Counts.value (by omega)] <;>
      simp [some]

/-- After a mismatch the block of a long push goes back. -/
theorem mismatchSize (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (small : n ≤ 10000)
    (field : readLE m (R.sp + 212#64) 4 = size) (kind : FieldSize size n cap)
    (block : cap ≠ 0 → readLE m (R.sp + 184#64) 8 = ptr) :
    CheckedArrives p ⟨verifyEntry + 1834, r, m⟩ fun t =>
      Regs (R.nested x y z) t.regs ∧ t.mem = m ∧
      if cap = 0 then t.pc = verifyEntry + 1852
      else t.pc = (HeapService.free).base ∧ t.regs 1 = verifyEntry + 1852 ∧ t.regs 10 = ptr := by
  have r2 := (nestedRegs hold).1
  obtain ⟨low, test, -⟩ := fieldTest kind small
  refine enterNested 180 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, field, low, test]
  by_cases none : cap = 0
  · simp only [none, decide_true, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, by dsimp only; decide⟩
  · have block := block none
    simp only [none, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, block]
    exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- Then the status is set. -/
theorem mismatchStatus (linked : Linked p m) (hold : Regs (R.nested x y z) r) (some : R.err ≠ 0)
    (own : DataAccess p.writable R.err 4) :
    CheckedArrives p ⟨verifyEntry + 1852, r, m⟩ fun t =>
      t.pc = verifyEntry + 1608 ∧ Regs (R.nested x y z) t.regs ∧
      t.mem = storeLE 4 m R.err 41#64 := by
  have r8 := (nestedRegs hold).2.2.2.2.1
  have present : (R.err == 0#64) = false := by simpa using some
  refine enterNested 198 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [r8, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked [r8]
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by nested_kept), rfl⟩

/-- After a match the block of a long push goes back as well. -/
theorem matchSize (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (small : n ≤ 10000)
    (field : readLE m (R.sp + 212#64) 4 = size) (kind : FieldSize size n cap)
    (block : cap ≠ 0 → readLE m (R.sp + 184#64) 8 = ptr) :
    CheckedArrives p ⟨verifyEntry + 1952, r, m⟩ fun t =>
      Regs (R.nested x y z) t.regs ∧ t.mem = m ∧
      if cap = 0 then t.pc = verifyEntry + 1960
      else t.pc = (HeapService.free).base ∧ t.regs 1 = verifyEntry + 2046 ∧ t.regs 10 = ptr := by
  have r2 := (nestedRegs hold).1
  obtain ⟨low, -, test⟩ := fieldTest kind small
  refine enterNested 298 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, field, low, test]
  by_cases none : cap = 0
  · simp only [none, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, by dsimp only; decide⟩
  · have block := block none
    simp only [none, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, block]
    exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The two ways join. -/
theorem matchJoin (linked : Linked p m) (hold : Regs (R.nested x y z) r) :
    CheckedArrives p ⟨verifyEntry + 2046, r, m⟩ fun t =>
      t.pc = verifyEntry + 1960 ∧ Regs (R.nested x y z) t.regs ∧ t.mem = m := by
  refine enterNested 392 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [] 306
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by nested_kept), rfl⟩

/-- The call of VerifyWitnessProgram. -/
theorem nestedCall (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (field : readLE m (R.sp + 52#64) 4 = word version)
    (few : version < 2 ^ 31)
    (place : readLE m R.sp 8 = R.sp + 104#64) :
    CheckedArrives p ⟨verifyEntry + 1960, r, m⟩ fun t =>
      t.pc = CoreWitness.programEntry ∧ t.regs 1 = verifyEntry + 1978 ∧
      Regs (R.nested x y z) t.regs ∧
      t.regs 10 = R.witness ∧ t.regs 11 = word version ∧ t.regs 12 = R.sp + 104#64 ∧
      t.regs 13 = R.flags ∧ t.regs 14 = R.checker ∧ t.regs 15 = R.err ∧ t.regs 16 = 1 ∧
      t.mem = m := by
  obtain ⟨r2, -, -, -, r8, r18, -, r20, r9, -⟩ := nestedRegs hold
  have sign := X86.Counts.signed (n := version) few
  refine enterNested 306 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, r8, r9, r18, r20, field, sign, place]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by nested_kept), rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-- The witness program has failed. -/
theorem nestedFailed (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (value : r 10 = 0#64) :
    CheckedArrives p ⟨verifyEntry + 1978, r, m⟩ fun t =>
      t.pc = verifyEntry + 1608 ∧ Regs (R.nested x y z) t.regs ∧
      t.mem = storeLE 8 m (R.sp + 16#64) 0 := by
  have r2 := (nestedRegs hold).1
  refine enterNested 324 linked (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, value, beq_self_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by nested_kept), rfl⟩

/-- The witness program has succeeded, and the stack is cut to one element. -/
theorem nestedPassed (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (value : r 10 = 1#64) :
    CheckedArrives p ⟨verifyEntry + 1978, r, m⟩ fun t =>
      t.pc = CoreWitness.resizeEntry ∧ t.regs 1 = verifyEntry + 1992 ∧
      Regs (R.nested x y z) t.regs ∧ t.regs 10 = R.sp + 56#64 ∧ t.regs 11 = 1 ∧
      t.mem = storeLE 8 m (R.sp + 16#64) 1 := by
  obtain ⟨r2, -, -, -, -, -, -, -, -, r26, -⟩ := nestedRegs hold
  refine enterNested 324 linked (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, value, show (1#64 == 0#64) = false by decide, Bool.false_eq_true,
    ↓reduceIte]
  rv_steps 1 code ex room [r26]
  exact ⟨_, .refl, by dsimp only; decide, rfl, keepRegs hold (by nested_kept), rfl, rfl, rfl⟩

/-- After a failure the block of a long redeem script goes back. -/
theorem nestedSize (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (small : l ≤ 520)
    (size : readLE m (R.sp + 180#64) 4 = heldSize l)
    (block : ¬l ≤ 28 → readLE m (R.sp + 152#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 1608, r, m⟩ fun t =>
      Regs (R.nested x y z) t.regs ∧ t.mem = m ∧
      if l ≤ 28 then t.pc = verifyEntry + 932
      else t.pc = (HeapService.free).base ∧ t.regs 1 = verifyEntry + 1626 ∧ t.regs 10 = dst := by
  have r2 := (nestedRegs hold).1
  refine enterPiece .redeem 560 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, size, heldSigned small, (sizeTests small).1]
  by_cases short : l ≤ 28
  · simp only [short, decide_true, ↓reduceIte]
    exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl, by dsimp only; decide⟩
  · have block := block short
    simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, block]
    exact ⟨_, .refl, keepRegs hold (by nested_kept), rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The two ways join. -/
theorem nestedJoin (linked : Linked p m) (hold : Regs (R.nested x y z) r) :
    CheckedArrives p ⟨verifyEntry + 1626, r, m⟩ fun t =>
      t.pc = verifyEntry + 932 ∧ Regs (R.nested x y z) t.regs ∧ t.mem = m := by
  refine enterPiece .redeem 578 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by nested_kept), rfl⟩

/-- The verdict is false. -/
theorem nestedVerdict (linked : Linked p m) (hold : Regs (R.nested x y z) r) :
    CheckedArrives p ⟨verifyEntry + 932, r, m⟩ fun t =>
      t.pc = verifyEntry + 934 ∧ Regs (R.closing x y z 0) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, -, -, -, r23, r22, r27⟩ := nestedRegs hold
  refine enterPiece .tests 322 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [] 324
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.closing, VerifyCall.held, VerifyCall.live, put_apply, r3, r4, r24, r8,
      r18, r19, r20, r2, r23, r22, r27], rfl⟩

/-- After success the block of a long redeem script goes back. -/
theorem passedSize (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (small : l ≤ 520) (clean : R.flags &&& 256#64 = 0)
    (size : readLE m (R.sp + 180#64) 4 = heldSize l)
    (block : ¬l ≤ 28 → readLE m (R.sp + 152#64) 8 = dst) :
    CheckedArrives p ⟨verifyEntry + 1992, r, m⟩ fun t => t.mem = m ∧
      if l ≤ 28 then t.pc = verifyEntry + 988 ∧ Regs R.ended t.regs
      else t.pc = (HeapService.free).base ∧ t.regs 1 = verifyEntry + 2026 ∧ t.regs 10 = dst ∧
        Regs (R.nested x y z) t.regs := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, -, r21, -⟩ := nestedRegs hold
  have clean' : R.flags &&& 256#64 = 0#64 := clean
  refine enterNested 338 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, size, heldSigned small, (sizeTests small).2]
  by_cases short : l ≤ 28
  · simp only [short, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r9, clean', bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    rv_steps 1 code ex room []
    exact ⟨_, .refl, rfl, by dsimp only; decide, by
      simp [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live, put_apply, r2, r3, r4, r24,
        r8, r18, r19, r20, r21]⟩
  · have block := block short
    simp only [short, not_false_eq_true, decide_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, block]
    exact ⟨_, .refl, rfl, by dsimp only [HeapService.base]; decide, rfl, rfl,
      keepRegs hold (by nested_kept)⟩

/-- After it the verdict is true. There was a witness program. -/
theorem passedJoin (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.nested x y z) r) (clean : R.flags &&& 256#64 = 0)
    (had : readLE m (R.sp + 16#64) 8 = 1#64) :
    CheckedArrives p ⟨verifyEntry + 2026, r, m⟩ fun t =>
      t.pc = verifyEntry + 988 ∧ Regs R.ended t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r8, r18, r19, r20, r9, -, r21, -⟩ := nestedRegs hold
  have clean' : R.flags &&& 256#64 = 0#64 := clean
  have whole := linked
  refine enterNested 372 linked (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [r9, clean', bne, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex linked []
  refine enterPiece .tests 292 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, had, oneTest, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only; decide, by
    simp [Regs, VerifyCall.ended, VerifyCall.held, VerifyCall.live, put_apply, r2, r3, r4, r24,
      r8, r18, r19, r20, r21], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
