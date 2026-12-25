import BtcLean.Impl.ISA.RV64.CoreEvalAnswerItem
import BtcLean.Impl.ISA.RV64.CoreEvalAppendStore

/-!
  # The code of EQUAL that adds the answer on RV64

  The answer is a copy of a static vector. The copy is empty or one byte
  long.

  Checked claims:
  * `equalAppend`: the code does all steps that add an element.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.beyond StackReads.beyondTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {E : EvalCall} {out ptr b : Word}
  {cap n len : Nat} {bit : Bool} {u : State}

/-- The answer selects the static vector. -/
private theorem answerPicked (linked : Linked p m) (hold : EvalHold E r)
    (regs : Regs ((25, placeAt out n) :: answerLeft bit) r) :
    CheckedArrives p ⟨evalEntry + 6274, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs ((25, placeAt out n) :: (26, answerAt bit) :: answerLeft bit) t.regs ∧
      t.pc = evalEntry + 6292 := by
  simp only [Regs, answerLeft, List.forall_mem_cons] at regs
  obtain ⟨r25, r8, r20, -⟩ := regs
  refine enterPiece .compare 112 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  cases bit
  · have same : (answerBit false == 0#64) = true := by decide
    rv_steps 2 code ex linked [r8, same, bne] 130
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      List.forall_mem_cons.mpr ⟨r25, List.forall_mem_cons.mpr ⟨by
          simp only [put_apply, ↓reduceIte, Nat.reduceEqDiff]
          decide,
        by simp [answerLeft, put_apply, r8, r20]⟩⟩, by dsimp only; decide⟩
  · have same : (answerBit true == 0#64) = false := by decide
    rv_steps 1 code ex linked [r8, same, bne]
    exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
      List.forall_mem_cons.mpr ⟨r25, List.forall_mem_cons.mpr ⟨by
          simp only [put_apply, ↓reduceIte, Nat.reduceEqDiff]
          decide,
        by simp [answerLeft, put_apply, r8, r20]⟩⟩, by dsimp only; decide⟩

/-- The new header is cleared and the block is requested. -/
private theorem answerClear (hold : EvalHold E r)
    (regs : Regs ((25, placeAt out n) :: (26, answerAt bit) :: answerLeft bit) r)
    (at_ : Appending p E out cap n (answerAt bit) ptr len m)
    (ranges : AppendRoom p E out cap n (answerAt bit)) (size : len = answerSize bit) :
    CheckedArrives p ⟨evalEntry + 6292, r, m⟩ fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp [(120#64, 8)]) m t.mem ∧
      Cells t.mem E.sp [(120#64, 8, word len)] ∧ EvalHold E t.regs ∧
      Regs ((25, placeAt out n) :: (26, answerAt bit) :: answerLeft bit) t.regs ∧
      if len = 0 then t.pc = evalEntry + 6354 + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 6354 ∧ t.regs 10 = word len := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, answerLeft, List.forall_mem_cons] at regs
  obtain ⟨r25, r26, r8, r20, -⟩ := regs
  have whole := at_.linked
  have room := ranges.room
  have stop := at_.stop
  have source := at_.source
  have end_ := at_.sourceEnd
  have differ : (placeAt out n == out + word (24 * cap)) = false := by simpa using ranges.some
  have differ' : (out + word (24 * cap) == placeAt out n) = false := by
    simpa using Ne.symm ranges.some
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have write := ranges.write
  have even := ranges.even
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  have v16 := field_access ranges.vecRead ranges.vecEven 16#64 8 (by decide) (by decide)
  have i0 := first_access ranges.itemRead ranges.itemEven 8 (by decide) (by decide)
  have i8 := field_access ranges.itemRead ranges.itemEven 8#64 8 (by decide) (by decide)
  refine enterPiece .compare 130 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  by_cases none : len = 0
  · subst none
    have zero : word 0 = 0#64 := rfl
    rw [zero, BitVec.add_zero] at end_
    rv_steps 7 code ex room [r2, r9, r25, r26, stop, differ, differ', source, end_, bne,
      StackReads.beyond away, beq_self_eq_true, BitVec.add_right_neg]
    obtain ⟨heap, eq⟩ : ∃ heap, heap = storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
        (placeAt out n) 0#64) (placeAt out n + 8#64) 0#64) (placeAt out n + 16#64) 0#64)
        (E.sp + 120#64) 0#64 := ⟨_, rfl⟩
    have changes : Changes ((placeAt out n, 24) :: spots E.sp [(120#64, 8)]) m heap := by
      rw [eq]
      exact answerCleared
    have cells : Cells heap E.sp [(120#64, 8, word 0)] := by
      simp [Cells, eq, zero, X86.StackReads.eight]
    rw [← eq] at code ⊢
    refine enterPiece .mid 938 (whole.changes changes (List.forall_mem_cons.mpr
      ⟨write, List.forall_mem_singleton.mpr (room.own 120#64 8 (by decide))⟩)) (by decide)
      fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 1 code ex room []
    exact ⟨_, .refl, changes, cells, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, answerLeft, put_apply, r25, r26, r8, r20], by dsimp only; decide, rfl⟩
  · have some : (ptr + word len == ptr) = false :=
      X86.Counts.differ ptr (by omega) (by rw [size]; cases bit <;> decide)
    have signed := signedNonneg (n := len) (by rw [size]; cases bit <;> decide)
    rv_steps 8 code ex room [r2, r9, r25, r26, stop, signed, X86.Counts.distance, X86.Counts.span,
      differ, differ', source, end_, bne, some, StackReads.beyond away, decide_true]
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, answerCleared, by simp [Cells, X86.StackReads.eight],
      hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, answerLeft, put_apply, r25, r26, r8, r20],
      by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The header receives the block, and one byte is copied for a true answer. -/
private theorem answerStored (size : len = answerSize bit)
    (at_ : Appending p E out cap n (answerAt bit) ptr len m)
    (ranges : AppendRoom p E out cap n (answerAt bit)) (hold : EvalHold E r)
    (cells : Cells m E.sp [(120#64, 8, word len)])
    (regs : Regs ((25, placeAt out n) :: (26, answerAt bit) :: answerLeft bit) r) (r15 : r 15 = b)
    (byte : len = 1 → SingleByte p E (placeAt out n) (answerAt bit) ptr b) :
    CheckedArrives p ⟨evalEntry + 6354 + 2#64, r, m⟩ fun t =>
      Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
        Written E (placeAt out n) b len t.mem ∧ (len = 1 → t.mem b = m ptr) ∧
        AnswerDone E (evalEntry + 6420) bit t := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, answerLeft, List.forall_mem_cons] at regs
  obtain ⟨r25, r26, r8, r20, -⟩ := regs
  have small : len ≤ 1 := by rw [size]; cases bit <;> decide
  have spill : readLE m (E.sp + 120#64) 8 = word len := cells _ (List.mem_singleton_self _)
  have whole := at_.linked
  have room := ranges.room
  have write := ranges.write
  have even := ranges.even
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have x8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  have i0 := first_access ranges.itemRead ranges.itemEven 8 (by decide) (by decide)
  have i8 := field_access ranges.itemRead ranges.itemEven 8#64 8 (by decide) (by decide)
  have cond := signedOver (n := len) (k := 1) (by omega) (by decide)
  have most : ¬1 < len := by omega
  rw [show evalEntry + 6354 + 2#64 = Piece.compare.base + 194 by decide]
  refine enterPiece .compare 194 whole rfl fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 3 code ex room [r2, r25, r15, spill, BitVec.add_comm (word len) b] 210
  obtain ⟨heap, eq⟩ : ∃ heap, heap = storeLE 8 (storeLE 8 (storeLE 8 m (placeAt out n) b)
      (placeAt out n + 8#64) b) (placeAt out n + 16#64) (b + word len) := ⟨_, rfl⟩
  obtain ⟨built, one, two, now⟩ := at_.headed ranges eq
  rw [← eq] at code ⊢
  have last := now.last
  have source := now.source
  have end_ := now.sourceEnd
  rv_steps 2 code ex room [r26, r25, source, end_, X86.Counts.distance, X86.Counts.span, cond,
    most, decide_false]
  refine enterPiece .late 822 now.linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  have finish (u : State) (at_' : u.pc = evalEntry + 6408) (g9 : u.regs 9 = E.vec)
      (g15 : u.regs 15 = b) (g25 : u.regs 25 = placeAt out n) (g26 : u.regs 26 = word len)
      (holdG : EvalHold E u.regs) (left : Regs (answerLeft bit) u.regs)
      (last' : u.mem = if len = 1 then storeLE 1 heap b (readLE heap ptr 1) else heap) :
      CheckedArrives p u fun t =>
        Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
          Written E (placeAt out n) b len t.mem ∧ (len = 1 → t.mem b = m ptr) ∧
          AnswerDone E (evalEntry + 6420) bit t := by
    obtain ⟨pc, g, heap'⟩ := u
    dsimp only at at_' g9 g15 g25 g26 last'
    subst at_'
    obtain ⟨atT, oneT, twoT, rest⟩ := at_.short ranges byte built one two small last'
    have lastT := atT.last
    refine enterPiece .compare 246 atT.linked (by decide) fun code ex => ?_
    simp only [Piece.image] at code ex
    rv_steps 2 code ex room [g9, g15, g25, g26, lastT] 258
    obtain ⟨keep, done⟩ := Appending.written ranges oneT twoT rfl
    exact ⟨_, .refl, (rest _ keep).1, done, (rest _ keep).2,
      holdG.keep (by simp [evalKept, put_apply]),
      by simpa [Regs, answerLeft, put_apply] using left, by dsimp only; decide⟩
  by_cases single : len = 1
  · obtain ⟨from_, into, -⟩ := byte single
    have same : (word len == 1#64) = true := by rw [single]; decide
    rv_steps 3 code ex room [same, r15]
    refine finish _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only
      decide
    · exact r9
    · exact r15
    · exact r25
    · rfl
    · exact hold.keep (by simp [evalKept, put_apply])
    · simp [Regs, answerLeft, put_apply, r8, r20]
    · exact (ite_eq_left single).symm
  · have same : (word len == 1#64) = false := by
      rw [show len = 0 by omega]
      decide
    rv_steps 2 code ex room [same]
    refine finish _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only
      decide
    · exact r9
    · exact r15
    · exact r25
    · rfl
    · exact hold.keep (by simp [evalKept, put_apply])
    · simp [Regs, answerLeft, put_apply, r8, r20]
    · exact (ite_eq_right single).symm

/-- A full stack goes to the growing insertion. -/
private theorem answerFull (hold : EvalHold E r)
    (regs : Regs ((25, placeAt out n) :: (26, answerAt bit) :: answerLeft bit) r)
    (at_ : Appending p E out n n (answerAt bit) ptr len m)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 6292, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs (answerLeft bit) t.regs ∧ t.pc = growEntry ∧ t.regs 1 = evalEntry + 11334 ∧
      t.regs 10 = E.vec ∧ t.regs 11 = placeAt out n ∧ t.regs 12 = answerAt bit := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, answerLeft, List.forall_mem_cons] at regs
  obtain ⟨r25, r26, r8, r20, -⟩ := regs
  have whole := at_.linked
  have stop := at_.stop
  have same : (placeAt out n == out + word (24 * n)) = true := by simp [placeAt]
  have same' : (out + word (24 * n) == placeAt out n) = true := by simp [placeAt]
  have v16 := field_access read even 16#64 8 (by decide) (by decide)
  refine enterPiece .compare 130 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 2 code ex whole [r9, r25, stop, same, same', bne]
  refine enterPiece .mid 944 whole (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex whole [r9, r25, r26]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, answerLeft, put_apply, r8, r20], by dsimp only; decide, rfl, rfl, rfl, rfl⟩

/-- The code continues after the element. -/
private theorem answerAfter (hold : EvalHold E r) (regs : Regs (answerLeft bit) r)
    (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 11334, r, m⟩ fun t => t.mem = m ∧
      AnswerDone E (evalEntry + 6420) bit t := by
  refine enterPiece .mid 954 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, rfl, hold, regs, by dsimp only; decide⟩

/-- operator new returns the block. -/
private theorem answerTaken (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 6354, r, m⟩ fun t =>
      t = ⟨evalEntry + 6354 + 2#64, Btcd.RiscV.put r 15 (r 10), m⟩ := by
  refine enterPiece .compare 192 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  rw [show evalEntry + 6354 + 2#64 = Piece.compare.base + 194 by decide]
  rv_steps 1 code ex linked [] 194
  exact ⟨_, .refl, rfl⟩

/-- The code of EQUAL adds the answer. -/
theorem equalAppend (size : len = answerSize bit) (hold : EvalHold E u.regs)
    (regs : Regs ((25, placeAt out n) :: answerLeft bit) u.regs) (pc : u.pc = evalEntry + 6274)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    AppendCode p E out cap n (answerAt bit) ptr len u (evalEntry + 6354) (evalEntry + 6406)
      (evalEntry + 11334) [(120#64, 8)] [(120#64, 8, word len)]
      ((25, placeAt out n) :: (26, answerAt bit) :: answerLeft bit) [] (answerLeft bit)
      (AnswerDone E (evalEntry + 6420) bit) := by
  have few : len ≤ 1 := by rw [size]; cases bit <;> decide
  obtain ⟨pcU, r, m⟩ := u
  subst pc
  refine ⟨by decide, by simp [saved, answerLeft], fun words ranges => ?_,
    fun r m linked => answerTaken linked, fun r m b words ranges cells hold regs block byte => ?_,
    fun r m b long => absurd few (by omega), fun full words => ?_,
    fun r m out cap words hold regs => answerAfter hold regs words.linked⟩
  · refine runThen (answerPicked words.linked hold regs) ?_
    rintro ⟨pc, g, heap⟩ ⟨rfl, holdG, regsG, rfl⟩
    exact answerClear holdG regsG words ranges size
  · simp only [few, ↓reduceIte]
    exact answerStored size words ranges hold cells regs block byte
  · subst full
    refine runThen (answerPicked words.linked hold regs) ?_
    rintro ⟨pc, g, heap⟩ ⟨rfl, holdG, regsG, rfl⟩
    exact answerFull holdG regsG words read even

end BtcLean.Impl.ISA.RV64.CoreEval
