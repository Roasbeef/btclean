import BtcLean.Impl.ISA.RV64.CoreExecuteEnterCode

/-!
  # The length test and the exit of RV64 ExecuteWitnessScript

  After the copy the function looks at the length of each element. At the
  end it releases the elements, the outer block and its frame.

  Checked claims:
  * Every part has the expected registers and stores.
  * The function returns the value of S2.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (keepRegs joinRegs headRegs)
open CoreSpend hiding Linked
open Execute
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {C : ExecuteCall} {r : Nat → Word}
  {cur a b out stop value : Word} {l n : Nat}

/-- Show that a step gives the registers of a list. -/
local macro "ews_regs" "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Regs, ExecuteCall.freeing, ExecuteCall.live, put_apply, $facts,*])

/-- The registers during the length test. -/
def ExecuteCall.measuring (C : ExecuteCall) (out cur stop : Word) : List (Nat × Word) :=
  C.holding out stop ++ [(12, 520), (15, cur)]

/-- The registers one by one. -/
theorem measuringRegs (h : Regs (C.measuring out cur stop) r) :
    r 2 = C.sp ∧ r 9 = out ∧ r 8 = stop ∧ r 12 = 520 ∧ r 15 = cur :=
  have ⟨r2, r9, r8⟩ := holdingRegs (headRegs h)
  ⟨r2, r9, r8, h (12, _) (by simp [ExecuteCall.measuring]),
    h (15, _) (by simp [ExecuteCall.measuring])⟩

/-- The end of the elements is stored, and the test starts with the first
one. -/
theorem checkStart (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    {src dst : Word} (hold : Regs (C.copying src dst stop) r) (end_ : dst = out + word (24 * n))
    (some : n ≠ 0) (few : n ≤ 8000512) (first : readLE m (C.sp + 32#64) 8 = out)
    (old : C.version ≠ 3#64) :
    CheckedArrives p ⟨executeEntry + 222, r, m⟩ fun t =>
      t.pc = executeEntry + 250 ∧ Regs (C.measuring out out dst) t.regs ∧
      t.mem = storeLE 8 m (C.sp + 40#64) dst := by
  obtain ⟨r2, r9, r8, r20, r23⟩ := copyingRegs hold
  have r22 := (executeRegs (headRegs hold)).2.2.2.2.2.2.1
  have old : (C.version == 3#64) = false := by simpa using old
  have test : (out == out + word (24 * n)) = false := by
    rw [Bool.beq_comm]
    exact X86.Counts.differ out (by omega) (by omega)
  subst end_
  refine enterPiece .check 0 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 4 code ex room [r2, r8, r22, old, first, test, Bool.false_eq_true, ↓reduceIte] 28
  exact ⟨_, .refl, by dsimp only; decide, joinRegs (joinRegs (keepRegs (headRegs hold)
    (by ews_kept)) (by simp [Regs, put_apply, r8])) (by simp [Regs, put_apply]), rfl⟩

/-- One element is measured. -/
theorem checkRow (linked : Linked p m) (hold : Regs (C.measuring out cur stop) r)
    (read : Span p.readable cur 24) (even : cur.toNat % 8 = 0) (first : readLE m cur 8 = a)
    (last : readLE m (cur + 8#64) 8 = a + word l) (small : l ≤ 4000000) :
    CheckedArrives p ⟨executeEntry + 250, r, m⟩ fun t =>
      t.mem = m ∧
      if l ≤ 520 then t.pc = executeEntry + (if stop = cur + 24#64 then 494 else 250) ∧
        Regs (C.measuring out (cur + 24#64) stop) t.regs
      else t.pc = executeEntry + 260 ∧ Regs (C.holding out stop) t.regs := by
  obtain ⟨r2, r9, r8, r12, r15⟩ := measuringRegs hold
  have r0 := first_access read even 8 (by decide) (by decide)
  have r8' := field_access read even 8#64 8 (by decide) (by decide)
  have limit : (520 : Word).toNat = 520 := by decide
  refine enterPiece .check 28 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r15, r12, first, last, X86.Counts.distance, limit,
    X86.Counts.value (show l < 2 ^ 64 by omega)]
  by_cases short : l ≤ 520
  · simp only [short, decide_true, ↓reduceIte]
    rv_steps 1 code ex linked [r15, r8]
    refine ⟨_, .refl, rfl, ?_, joinRegs (keepRegs (headRegs hold) (by ews_kept))
      (by simp [Regs, put_apply, r12])⟩
    by_cases ends : stop = cur + 24#64
    · simp only [ends, beq_self_eq_true, ↓reduceIte]
      decide
    · simp only [beq_eq_false_iff_ne.mpr ends, ends, Bool.false_eq_true, ↓reduceIte]
      decide
  · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, .refl, rfl, by dsimp only; decide, keepRegs (headRegs hold) (by ews_kept)⟩

/-- An element is too long. -/
theorem checkFailed (linked : Linked p m) (hold : Regs (C.holding out stop) r)
    (some : C.err ≠ 0) (own : DataAccess p.writable C.err 4) :
    CheckedArrives p ⟨executeEntry + 260, r, m⟩ fun t =>
      t.pc = executeEntry + 272 ∧ Regs (C.freeing 0 out stop) t.regs ∧
      t.mem = storeLE 4 m C.err 5#64 := by
  obtain ⟨r2, r9, r8⟩ := holdingRegs hold
  obtain ⟨-, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs (headRegs hold)
  have present : (C.err == 0#64) = false := by simpa using some
  refine enterPiece .check 38 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r21, present, Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 code ex linked [r21] 50
  exact ⟨_, .refl, by dsimp only; decide, by ews_regs [r2, r3, r4, r27, r9, r8], rfl⟩

/-- The result is cleared before the release. -/
theorem checkZero (linked : Linked p m) (hold : Regs (C.holding out stop) r) :
    CheckedArrives p ⟨executeEntry + 270, r, m⟩ fun t =>
      t.pc = executeEntry + 272 ∧ Regs (C.freeing 0 out stop) t.regs ∧ t.mem = m := by
  obtain ⟨r2, r9, r8⟩ := holdingRegs hold
  obtain ⟨-, r3, r4, r27, r19, r24, r22, r21⟩ := executeRegs (headRegs hold)
  refine enterPiece .check 48 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [] 50
  exact ⟨_, .refl, by dsimp only; decide, by ews_regs [r2, r3, r4, r27, r9, r8], rfl⟩

/-- One element is released if it has a block. -/
theorem freeRow (linked : Linked p m) (hold : Regs (C.freeing value cur stop) r)
    (read : Span p.readable cur 24) (even : cur.toNat % 8 = 0) (first : readLE m cur 8 = a)
    (last : readLE m (cur + 16#64) 8 = b) :
    CheckedArrives p ⟨executeEntry + 272, r, m⟩ fun t =>
      Regs (C.freeing value cur stop) t.regs ∧ t.mem = m ∧
      if a = 0 then t.pc = executeEntry + 288
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = executeEntry + 288 ∧ t.regs 10 = a ∧
        t.regs 11 = b - a := by
  obtain ⟨r2, r3, r4, r27, r18, r9, r8⟩ := freeingRegs hold
  have r0 := first_access read even 8 (by decide) (by decide)
  have r16 := field_access read even 16#64 8 (by decide) (by decide)
  refine enterPiece .check 50 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked [r9, first]
  by_cases null : a = 0#64
  · simp only [null, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by ews_regs [r2, r3, r4, r27, r18, r9, r8], rfl, by dsimp only; decide⟩
  · have test : (a == 0#64) = false := beq_eq_false_iff_ne.mpr null
    simp only [test, null, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex linked [r9, last]
    exact ⟨_, .refl, by ews_regs [r2, r3, r4, r27, r18, r9, r8], rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl, by ews_regs [BitVec.sub_eq_add_neg]⟩

/-- The next element. After the last one the start is loaded. -/
theorem freeNext (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs (C.freeing value cur stop) r) (first : readLE m (C.sp + 32#64) 8 = out) :
    CheckedArrives p ⟨executeEntry + 288, r, m⟩ fun t => t.mem = m ∧
      if stop = cur + 24#64 then t.pc = executeEntry + 296 ∧
        Regs (C.freeing value out stop) t.regs
      else t.pc = executeEntry + 272 ∧ Regs (C.freeing value (cur + 24#64) stop) t.regs := by
  obtain ⟨r2, r3, r4, r27, r18, r9, r8⟩ := freeingRegs hold
  refine enterPiece .check 66 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r8, r9, bne]
  by_cases same : stop = cur + 24#64
  · simp only [same, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, first] 74
    exact ⟨_, .refl, rfl, by dsimp only; decide, by ews_regs [r2, r3, r4, r27, r18, r8, same]⟩
  · simp only [beq_eq_false_iff_ne.mpr same, same, Bool.not_false, ↓reduceIte]
    exact ⟨_, .refl, rfl, by dsimp only; decide, by ews_regs [r2, r3, r4, r27, r18, r8]⟩

/-- The registers without a loop. -/
def ExecuteCall.closed (C : ExecuteCall) (value : Word) : List (Nat × Word) :=
  C.live ++ [(18, value)]

/-- The registers one by one. -/
theorem closedRegs (h : Regs (C.closed value) r) : r 2 = C.sp ∧ r 3 = C.g 3 ∧ r 4 = C.g 4 ∧
    r 27 = C.cell ∧ r 18 = value := by
  simpa [Regs, ExecuteCall.closed, ExecuteCall.live] using h

/-- They are kept by every callee. -/
theorem closedOwn : ∀ v ∈ C.closed value, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) := by
  simp [ExecuteCall.closed, ExecuteCall.live, CoreSha.saved]

/-- The outer block is released if there is one. -/
theorem freeOuter (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs (C.freeing value out stop) r) (last : readLE m (C.sp + 48#64) 8 = b) :
    CheckedArrives p ⟨executeEntry + 296, r, m⟩ fun t =>
      Regs (C.closed value) t.regs ∧ t.mem = m ∧
      if out = 0 then t.pc = executeEntry + 312
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = executeEntry + 312 ∧ t.regs 10 = out ∧
        t.regs 11 = b - out := by
  obtain ⟨r2, r3, r4, r27, r18, r9, r8⟩ := freeingRegs hold
  refine enterPiece .check 74 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r9]
  by_cases null : out = 0#64
  · simp only [null, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, .refl, by ews_regs [ExecuteCall.closed, r2, r3, r4, r27, r18], rfl,
      by dsimp only; decide⟩
  · have test : (out == 0#64) = false := beq_eq_false_iff_ne.mpr null
    simp only [test, null, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 code ex room [r2, r9, last]
    exact ⟨_, .refl, by ews_regs [ExecuteCall.closed, r2, r3, r4, r27, r18], rfl,
      by dsimp only [HeapService.base]; decide, rfl, rfl, by ews_regs [BitVec.sub_eq_add_neg]⟩

/-- The epilogue. -/
theorem executeLeave (linked : Linked p m) (room : Room p 67520 176 0 C.sp)
    (hold : Regs (C.closed value) r)
    (seen : GuardSeen p m (C.sp - BitVec.ofNat 64 67520) (67520 + 176) C.cell C.guard)
    (cells : Cells m C.sp C.cells) (even : C.back.toNat % 2 = 0) :
    CheckedArrives p ⟨executeEntry + 312, r, m⟩ fun t =>
      CallSite (C.sp + 176#64) C.g C.back t ∧ t.regs 10 = value ∧ t.mem = m := by
  obtain ⟨r2, r3, r4, r27, r18⟩ := closedRegs hold
  have s2 := seen.read
  simp only [Cells, ExecuteCall.cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨-, -, c0, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c9, c8, c1⟩ := cells
  refine enterPiece .check 90 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex room [r2, r27, c0, seen.value, bne, BitVec.xor_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 code ex room [r2, r18, c27, c26, c25, c24, c23, c22, c21, c20, c19, c18, c9, c8, c1]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [CoreSha.saved, put_apply, r3, r4]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreWitness
