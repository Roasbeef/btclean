import BtcLean.Impl.ISA.RV64.CoreScriptHashLockCode

/-!
  # The release of both stacks on RV64

  At the end VerifyScript releases the copy of the stack and then the stack.
  For each it releases the elements first and then the outer block.

  Checked claims:
  * Each element with a block is released with its capacity.
  * After the last one the outer block is released with its size.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open CoreEval (Linked Regs)
open CoreSpend hiding Linked

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {R : VerifyCall} {r : Nat → Word}
  {v a b n cur stop : Word}

/-- The registers during the release. -/
def VerifyCall.closed (R : VerifyCall) (v : Word) : List (Nat × Word) := R.live ++ [(21, v)]

/-- The registers of the loop over the copy. -/
def VerifyCall.copyLoop (R : VerifyCall) (v a b n cur : Word) : List (Nat × Word) :=
  R.closed v ++ [(23, a), (22, b), (27, n), (8, cur)]

/-- The registers of the loop over the stack. -/
def VerifyCall.stackLoop (R : VerifyCall) (v cur stop : Word) : List (Nat × Word) :=
  R.closed v ++ [(8, cur), (9, stop)]

/-- Show that a step gives the registers of a list. -/
local macro "free_regs" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Regs, VerifyCall.copyLoop, VerifyCall.stackLoop, VerifyCall.closed, VerifyCall.live,
    put_apply, $facts,*])

/-- The registers one by one. -/
theorem copyLoopRegs (h : Regs (R.copyLoop v a b n cur) r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧
    r 4 = R.g 4 ∧ r 24 = R.cell ∧ r 21 = v ∧ r 23 = a ∧ r 22 = b ∧ r 27 = n ∧ r 8 = cur := by
  simpa [Regs, VerifyCall.copyLoop, VerifyCall.closed, VerifyCall.live] using h

/-- The same for the loop over the stack. -/
theorem stackLoopRegs (h : Regs (R.stackLoop v cur stop) r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧
    r 4 = R.g 4 ∧ r 24 = R.cell ∧ r 21 = v ∧ r 8 = cur ∧ r 9 = stop := by
  simpa [Regs, VerifyCall.stackLoop, VerifyCall.closed, VerifyCall.live] using h

/-- The release of the copy starts. -/
theorem freeCopyStart {c : Word} (linked : Linked p m) (hold : Regs (R.leaving a b c v) r) :
    CheckedArrives p ⟨verifyEntry + 380, r, m⟩ fun t =>
      t.pc = verifyEntry + (if b = a then 408 else 386) ∧
      Regs (R.copyLoop v a b (c - a) a) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r23, r22, r27, r21⟩ : r 2 = R.sp ∧ r 3 = R.g 3 ∧ r 4 = R.g 4 ∧
      r 24 = R.cell ∧ r 23 = a ∧ r 22 = b ∧ r 27 = c - a ∧ r 21 = v :=
    ⟨hold (2, _) (by simp [VerifyCall.leaving, VerifyCall.held, VerifyCall.live]),
      hold (3, _) (by simp [VerifyCall.leaving, VerifyCall.held, VerifyCall.live]),
      hold (4, _) (by simp [VerifyCall.leaving, VerifyCall.held, VerifyCall.live]),
      hold (24, _) (by simp [VerifyCall.leaving, VerifyCall.held, VerifyCall.live]),
      hold (23, _) (by simp [VerifyCall.leaving]), hold (22, _) (by simp [VerifyCall.leaving]),
      hold (27, _) (by simp [VerifyCall.leaving]), hold (21, _) (by simp [VerifyCall.leaving])⟩
  refine enterPiece .start 380 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r22, r23]
  refine ⟨_, .refl, ?_, by free_regs [r2, r3, r4, r24, r23, r22, r27, r21,
    BitVec.sub_eq_add_neg], rfl⟩
  by_cases same : b = a
  · simp only [same, beq_self_eq_true, ↓reduceIte]
    decide
  · simp only [beq_eq_false_iff_ne.mpr same, same, Bool.false_eq_true, ↓reduceIte]
    decide

/-- One element of the copy is released if it has a block. -/
theorem freeCopyRow {x y : Word} (linked : Linked p m) (hold : Regs (R.copyLoop v a b n cur) r)
    (read : Span p.readable cur 24) (even : cur.toNat % 8 = 0) (first : readLE m cur 8 = x)
    (last : readLE m (cur + 16#64) 8 = y) :
    CheckedArrives p ⟨verifyEntry + 386, r, m⟩ fun t =>
      Regs (R.copyLoop v a b n cur) t.regs ∧ t.mem = m ∧
      if x = 0 then t.pc = verifyEntry + 402
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = verifyEntry + 402 ∧ t.regs 10 = x ∧
        t.regs 11 = y - x := by
  obtain ⟨r2, r3, r4, r24, r21, r23, r22, r27, r8⟩ := copyLoopRegs hold
  have r0 := first_access read even 8 (by decide) (by decide)
  have r16 := field_access read even 16#64 8 (by decide) (by decide)
  refine enterPiece .start 386 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r8, first]
  by_cases null : x = 0#64
  · simp only [null, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by free_regs [r2, r3, r4, r24, r21, r23, r22, r27, r8], rfl,
      by dsimp only; decide⟩
  · have test : (x == 0#64) = false := beq_eq_false_iff_ne.mpr null
    simp only [test, null, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [r8, last]
    exact ⟨_, .refl, by free_regs [r2, r3, r4, r24, r21, r23, r22, r27, r8], rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl, by free_regs [BitVec.sub_eq_add_neg]⟩

/-- The next element of the copy. -/
theorem freeCopyNext (linked : Linked p m) (hold : Regs (R.copyLoop v a b n cur) r) :
    CheckedArrives p ⟨verifyEntry + 402, r, m⟩ fun t =>
      t.pc = verifyEntry + (if b = cur + 24#64 then 408 else 386) ∧
      Regs (R.copyLoop v a b n (cur + 24#64)) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r21, r23, r22, r27, r8⟩ := copyLoopRegs hold
  refine enterPiece .start 402 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r8, r22, bne]
  refine ⟨_, .refl, ?_, by free_regs [r2, r3, r4, r24, r21, r23, r22, r27], rfl⟩
  by_cases same : b = cur + 24#64
  · simp only [same, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  · simp only [beq_eq_false_iff_ne.mpr same, same, Bool.not_false, ↓reduceIte]
    decide

/-- The outer block of the copy is released if there is one. -/
theorem freeCopyOuter (linked : Linked p m) (hold : Regs (R.copyLoop v a b n cur) r) :
    CheckedArrives p ⟨verifyEntry + 408, r, m⟩ fun t =>
      Regs (R.closed v) t.regs ∧ t.mem = m ∧
      if a = 0 then t.pc = verifyEntry + 424
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = verifyEntry + 424 ∧ t.regs 10 = a ∧
        t.regs 11 = n := by
  obtain ⟨r2, r3, r4, r24, r21, r23, r22, r27, r8⟩ := copyLoopRegs hold
  refine enterPiece .start 408 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r23]
  by_cases null : a = 0#64
  · simp only [null, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by free_regs [r2, r3, r4, r24, r21], rfl, by dsimp only; decide⟩
  · have test : (a == 0#64) = false := beq_eq_false_iff_ne.mpr null
    simp only [test, null, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [r23, r27]
    exact ⟨_, .refl, by free_regs [r2, r3, r4, r24, r21], rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The registers without a loop. -/
theorem closedRegs (h : Regs (R.closed v) r) : r 2 = R.sp ∧ r 3 = R.g 3 ∧ r 4 = R.g 4 ∧
    r 24 = R.cell ∧ r 21 = v := by
  simpa [Regs, VerifyCall.closed, VerifyCall.live] using h

/-- The release of the stack starts. -/
theorem freeStart (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.closed v) r) (first : readLE m (R.sp + 56#64) 8 = a)
    (last : readLE m (R.sp + 64#64) 8 = b) :
    CheckedArrives p ⟨verifyEntry + 424, r, m⟩ fun t =>
      t.pc = verifyEntry + (if a = b then 456 else 432) ∧ Regs (R.stackLoop v a b) t.regs ∧
      t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r21⟩ := closedRegs hold
  refine enterPiece .start 424 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, first, last]
  refine ⟨_, .refl, ?_, by free_regs [r2, r3, r4, r24, r21], rfl⟩
  by_cases same : a = b
  · simp only [same, beq_self_eq_true, ↓reduceIte]
    decide
  · simp only [beq_eq_false_iff_ne.mpr same, same, Bool.false_eq_true, ↓reduceIte]
    decide

/-- One element of the stack is released if it has a block. -/
theorem freeRow {x y : Word} (linked : Linked p m) (hold : Regs (R.stackLoop v cur stop) r)
    (read : Span p.readable cur 24) (even : cur.toNat % 8 = 0) (first : readLE m cur 8 = x)
    (last : readLE m (cur + 16#64) 8 = y) :
    CheckedArrives p ⟨verifyEntry + 432, r, m⟩ fun t =>
      Regs (R.stackLoop v cur stop) t.regs ∧ t.mem = m ∧
      if x = 0 then t.pc = verifyEntry + 448
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = verifyEntry + 448 ∧ t.regs 10 = x ∧
        t.regs 11 = y - x := by
  obtain ⟨r2, r3, r4, r24, r21, r8, r9⟩ := stackLoopRegs hold
  have r0 := first_access read even 8 (by decide) (by decide)
  have r16 := field_access read even 16#64 8 (by decide) (by decide)
  refine enterPiece .start 432 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r8, first]
  by_cases null : x = 0#64
  · simp only [null, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by free_regs [r2, r3, r4, r24, r21, r8, r9], rfl, by dsimp only; decide⟩
  · have test : (x == 0#64) = false := beq_eq_false_iff_ne.mpr null
    simp only [test, null, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [r8, last]
    exact ⟨_, .refl, by free_regs [r2, r3, r4, r24, r21, r8, r9], rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl, by free_regs [BitVec.sub_eq_add_neg]⟩

/-- The next element of the stack. After the last one the start is loaded. -/
theorem freeNext (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.stackLoop v cur stop) r) (first : readLE m (R.sp + 56#64) 8 = a) :
    CheckedArrives p ⟨verifyEntry + 448, r, m⟩ fun t => t.mem = m ∧
      if stop = cur + 24#64 then t.pc = verifyEntry + 456 ∧ Regs (R.stackLoop v stop a) t.regs
      else t.pc = verifyEntry + 432 ∧ Regs (R.stackLoop v (cur + 24#64) stop) t.regs := by
  obtain ⟨r2, r3, r4, r24, r21, r8, r9⟩ := stackLoopRegs hold
  refine enterPiece .start 448 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r8, r9, bne]
  by_cases same : stop = cur + 24#64
  · simp only [same, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, first] 456
    exact ⟨_, .refl, rfl, by dsimp only; decide, by free_regs [r2, r3, r4, r24, r21]⟩
  · simp only [beq_eq_false_iff_ne.mpr same, same, Bool.not_false, ↓reduceIte]
    exact ⟨_, .refl, rfl, by dsimp only; decide, by free_regs [r2, r3, r4, r24, r21, r9]⟩

/-- The outer block of the stack is released if there is one. -/
theorem freeOuter (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.stackLoop v cur a) r) (last : readLE m (R.sp + 72#64) 8 = b) :
    CheckedArrives p ⟨verifyEntry + 456, r, m⟩ fun t =>
      Regs (R.closed v) t.regs ∧ t.mem = m ∧
      if a = 0 then t.pc = verifyEntry + 472
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = verifyEntry + 472 ∧ t.regs 10 = a ∧
        t.regs 11 = b - a := by
  obtain ⟨r2, r3, r4, r24, r21, r8, r9⟩ := stackLoopRegs hold
  refine enterPiece .start 456 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r9]
  by_cases null : a = 0#64
  · simp only [null, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by free_regs [r2, r3, r4, r24, r21], rfl, by dsimp only; decide⟩
  · have test : (a == 0#64) = false := beq_eq_false_iff_ne.mpr null
    simp only [test, null, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, r9, last]
    exact ⟨_, .refl, by free_regs [r2, r3, r4, r24, r21], rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl, by free_regs [BitVec.sub_eq_add_neg]⟩

/-- The epilogue. -/
theorem verifyFrame (linked : Linked p m) (room : Room p 68496 720 0 R.sp)
    (hold : Regs (R.closed v) r)
    (seen : GuardSeen p m (R.sp - BitVec.ofNat 64 68496) (68496 + 720) R.cell R.guard)
    (cells : Cells m R.sp R.cells) (even : R.back.toNat % 2 = 0) :
    CheckedArrives p ⟨verifyEntry + 472, r, m⟩ fun t =>
      CallSite (R.sp + 720#64) R.g R.back t ∧ t.regs 10 = v ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r24, r21⟩ := closedRegs hold
  have s2 := seen.read
  simp only [Cells, VerifyCall.cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨c0, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c9, c8, c1⟩ := cells
  refine enterPiece .start 472 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r24, c0, seen.value, bne, BitVec.xor_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, r21, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c9, c8, c1]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [CoreSha.saved, put_apply, r3, r4]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
