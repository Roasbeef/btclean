import BtcLean.Impl.ISA.RV64.CoreEvalAnswerItem
import BtcLean.Impl.ISA.RV64.CoreEvalAppendStore
import BtcLean.Impl.ISA.RV64.CoreEvalWithinCode

/-!
  # The code of OP_WITHIN that adds the answer on RV64

  The answer is a copy of a static vector. The copy is empty or one byte
  long. The handler counts the elements itself.

  Checked claims:
  * `withinAppend`: the code does all steps that add an element.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.beyond)

set_option maxRecDepth 65536

private def answerRaw := isa_region coreRV64EvalScript 8478 150
private def growRaw := isa_region coreRV64EvalScript 11578 20
private def byteRaw := isa_region coreRV64EvalScript 13274 20
private def afterRaw := isa_region coreRV64EvalScript 3884 20

private def answerCode := answerRaw.val
private def growCode := growRaw.val
private def byteCode := byteRaw.val
private def afterCode := afterRaw.val

private def answerSlice : Slice := ⟨8478, answerCode, by decide +kernel, _, by decide +kernel,
  answerRaw.property⟩
private def growSlice : Slice := ⟨11578, growCode, by decide +kernel, _, by decide +kernel,
  growRaw.property⟩
private def byteSlice : Slice := ⟨13274, byteCode, by decide +kernel, _, by decide +kernel,
  byteRaw.property⟩
private def afterSlice : Slice := ⟨3884, afterCode, by decide +kernel, _, by decide +kernel,
  afterRaw.property⟩

variable {p : Permissions} {m : Memory} {r : Nat → Word} {E : EvalCall} {out ptr b : Word}
  {cap n len : Nat} {bit : Bool} {u : State}

/-- The size check of the loop after the push. -/
def WithinDone (E : EvalCall) (count : Nat) (t : State) : Prop :=
  EvalHold E t.regs ∧ t.pc = evalEntry + 484 ∧ t.regs 25 = E.altLast ∧ t.regs 26 = E.altFirst ∧
    t.regs 20 = third ∧ t.regs 12 = word count

/-- The registers before the push. -/
def withinStart (out : Word) (n : Nat) (bit : Bool) : List (Nat × Word) :=
  [(8, placeAt out n), (20, third), (26, answerBit bit)]

/-- The registers after the choice of the static vector. -/
private def withinLive (out : Word) (n : Nat) (bit : Bool) : List (Nat × Word) :=
  [(8, placeAt out n), (20, third), (25, answerAt bit)]

/-- The registers during the call for the block. -/
def withinAsk (out : Word) (n : Nat) (bit : Bool) (len : Nat) : List (Nat × Word) :=
  [(8, placeAt out n), (20, third), (25, answerAt bit), (26, word len)]

/-- The answer selects the static vector. -/
private theorem answerPicked (linked : Linked p m) (hold : EvalHold E r)
    (regs : Regs (withinStart out n bit) r) :
    CheckedArrives p ⟨evalEntry + 8478, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs (withinLive out n bit) t.regs ∧ t.pc = evalEntry + 8498 := by
  simp only [Regs, withinStart, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, r26, -⟩ := regs
  have true_ : answerSlice.base + 7102506#64 = coreRV64TrueVector := by decide
  have false_ : answerSlice.base + 7102530#64 = coreRV64FalseVector := by decide
  refine enterSlice answerSlice answerCode 0 linked rfl (by decide) fun code ex => ?_
  cases bit
  · have same : (answerBit false == 0#64) = true := by decide
    rv_steps 1 code ex linked [r26, same] 20
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), ?_, by dsimp only; decide⟩
    simp [Regs, withinLive, put_apply, r8, r20, false_, answerAt]
  · have same : (answerBit true == 0#64) = false := by decide
    rv_steps 2 code ex linked [r26, same] 20
    refine ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), ?_, by dsimp only; decide⟩
    simp [Regs, withinLive, put_apply, r8, r20, true_, answerAt]

/-- These stores clear the new header. -/
private theorem cleared :
    Changes ((placeAt out n, 24) :: spots E.sp []) m
      (storeLE 8 (storeLE 8 (storeLE 8 m (placeAt out n) 0#64)
        (placeAt out n + 8#64) 0#64) (placeAt out n + 16#64) 0#64) :=
  ((Changes.store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _).trans
    (.store (off := 8) List.mem_cons_self (by decide) rfl _ _)).trans
    (.store (off := 16) List.mem_cons_self (by decide) rfl _ _)

/-- The new header is cleared and the block is requested. -/
private theorem answerClear (hold : EvalHold E r)
    (regs : Regs (withinLive out n bit) r)
    (at_ : Appending p E out cap n (answerAt bit) ptr len m)
    (ranges : AppendRoom p E out cap n (answerAt bit)) (size : len = answerSize bit) :
    CheckedArrives p ⟨evalEntry + 8498, r, m⟩ fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp []) m t.mem ∧
      Cells t.mem E.sp [] ∧ EvalHold E t.regs ∧ Regs (withinAsk out n bit len) t.regs ∧
      if len = 0 then t.pc = evalEntry + 8550 + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 8550 ∧ t.regs 10 = word len := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, withinLive, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, r25, -⟩ := regs
  have whole := at_.linked
  have room := ranges.room
  have stop := at_.stop
  have source := at_.source
  have end_ := at_.sourceEnd
  have differ : (placeAt out n == out + word (24 * cap)) = false := by simpa using ranges.some
  have differ' : (out + word (24 * cap) == placeAt out n) = false := by
    simpa using Ne.symm ranges.some
  have write := ranges.write
  have even := ranges.even
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  have v16 := field_access ranges.vecRead ranges.vecEven 16#64 8 (by decide) (by decide)
  have i0 := first_access ranges.itemRead ranges.itemEven 8 (by decide) (by decide)
  have i8 := field_access ranges.itemRead ranges.itemEven 8#64 8 (by decide) (by decide)
  refine enterSlice answerSlice answerCode 20 whole rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · subst none
    have zero : word 0 = 0#64 := rfl
    rw [zero, BitVec.add_zero] at end_
    rv_steps 5 code ex room [r2, r9, r8, r25, stop, differ, differ', source, end_, bne,
      beq_self_eq_true, BitVec.add_right_neg]
    obtain ⟨heap, eq⟩ : ∃ heap, heap = storeLE 8 (storeLE 8 (storeLE 8 m
        (placeAt out n) 0#64) (placeAt out n + 8#64) 0#64) (placeAt out n + 16#64) 0#64 := ⟨_, rfl⟩
    have changes : Changes ((placeAt out n, 24) :: spots E.sp []) m heap := by
      rw [eq]
      exact cleared
    rw [← eq] at code ⊢
    refine enterSlice growSlice growCode 0 (whole.changes changes (List.forall_mem_cons.mpr
      ⟨write, by simp [spots]⟩)) rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room []
    exact ⟨_, .refl, changes, by simp [Cells], hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, withinAsk, put_apply, r8, r20, r25, word], by dsimp only; decide, rfl⟩
  · have some : (ptr + word len == ptr) = false :=
      X86.Counts.differ ptr (by omega) (by rw [size]; cases bit <;> decide)
    have signed := signedNonneg (n := len) (by rw [size]; cases bit <;> decide)
    rv_steps 7 code ex room [r2, r9, r8, r25, stop, signed, X86.Counts.distance, X86.Counts.span,
      differ, differ', source, end_, bne, some, decide_true]
    simp only [none, ↓reduceIte]
    exact ⟨_, .refl, cleared, by simp [Cells],
      hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, withinAsk, put_apply, r8, r20, r25],
      by dsimp only [HeapService.base]; decide, rfl, rfl⟩

/-- The number of elements after the push. -/
private theorem pushedCount (few : n ≤ 4000000) :
    (placeAt out n + (24#64 + -out)).sshiftRight 3 * third = word (n + 1) := by
  have := elements out (count := n + 1) (by omega)
  rwa [← BitVec.add_assoc, show out + word (24 * (n + 1)) = placeAt out n + 24#64 from
    placeNext out n, BitVec.add_assoc] at this

/-- The header receives the block, and one byte is copied for a true answer. -/
private theorem answerStored (size : len = answerSize bit) (few : n ≤ 4000000)
    (at_ : Appending p E out cap n (answerAt bit) ptr len m)
    (ranges : AppendRoom p E out cap n (answerAt bit)) (hold : EvalHold E r)
    (regs : Regs (withinAsk out n bit len) r) (r15 : r 15 = b)
    (byte : len = 1 → SingleByte p E (placeAt out n) (answerAt bit) ptr b) :
    CheckedArrives p ⟨evalEntry + 8550 + 2#64, r, m⟩ fun t =>
      Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
        Written E (placeAt out n) b len t.mem ∧ (len = 1 → t.mem b = m ptr) ∧
        WithinDone E (n + 1) t := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, withinAsk, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, r25, r26, -⟩ := regs
  have small : len ≤ 1 := by rw [size]; cases bit <;> decide
  have whole := at_.linked
  have room := ranges.room
  have write := ranges.write
  have even := ranges.even
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have v0 := first_access ranges.vecRead ranges.vecEven 8 (by decide) (by decide)
  have x8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  have i0 := first_access ranges.itemRead ranges.itemEven 8 (by decide) (by decide)
  have i8 := field_access ranges.itemRead ranges.itemEven 8#64 8 (by decide) (by decide)
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have cond := signedOver (n := len) (k := 1) (by omega) (by decide)
  have most : ¬1 < len := by omega
  have counted := pushedCount (out := out) few
  rw [show evalEntry + 8550 + 2#64 = answerSlice.base + 74#64 by decide]
  refine enterSlice answerSlice answerCode 74 whole rfl rfl fun code ex => ?_
  rv_steps 3 code ex room [r2, r8, r26, r15, BitVec.add_comm (word len) b] 84
  obtain ⟨heap, eq⟩ : ∃ heap, heap = storeLE 8 (storeLE 8 (storeLE 8 m (placeAt out n) b)
      (placeAt out n + 8#64) b) (placeAt out n + 16#64) (b + word len) := ⟨_, rfl⟩
  obtain ⟨built, one, two, now⟩ := at_.headed ranges eq
  rw [← eq] at code ⊢
  have source := now.source
  have end_ := now.sourceEnd
  rv_steps 2 code ex room [r25, r8, source, end_, X86.Counts.distance, X86.Counts.span, cond,
    most, decide_false]
  refine enterSlice byteSlice byteCode 0 now.linked rfl (by decide) fun code ex => ?_
  have finish (u : State) (at_' : u.pc = evalEntry + 8598) (g15 : u.regs 15 = b)
      (g8 : u.regs 8 = placeAt out n) (g25 : u.regs 25 = word len) (g20 : u.regs 20 = third)
      (holdG : EvalHold E u.regs)
      (last' : u.mem = if len = 1 then storeLE 1 heap b (readLE heap ptr 1) else heap) :
      CheckedArrives p u fun t =>
        Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
          Written E (placeAt out n) b len t.mem ∧ (len = 1 → t.mem b = m ptr) ∧
          WithinDone E (n + 1) t := by
    obtain ⟨pc, g, heap'⟩ := u
    dsimp only at at_' g8 g15 g20 g25 holdG last'
    subst at_'
    obtain ⟨atT, oneT, twoT, rest⟩ := at_.short ranges byte built one two small last'
    have g2 : g 2 = E.sp := holdG.all.1
    have g9 : g 9 = E.vec := holdG.all.2.2.2.1
    have lastT := atT.last
    have firstT := atT.begin_
    have alt := atT.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
    have altEnd := atT.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])
    refine enterSlice answerSlice answerCode 120 atT.linked rfl (by decide) fun code ex => ?_
    rv_steps 3 code ex room [g2, g9, g15, g25, g20, g8, lastT, firstT,
      counted, StackReads.beyond away, alt, altEnd]
    obtain ⟨keep, done⟩ := Appending.written ranges oneT twoT rfl
    exact ⟨_, .refl, (rest _ keep).1, done, (rest _ keep).2,
      holdG.keep (by simp [evalKept, put_apply]), by dsimp only; decide, rfl, rfl, g20, rfl⟩
  by_cases single : len = 1
  · obtain ⟨from_, into, -⟩ := byte single
    have same : (word len == 1#64) = true := by rw [single]; decide
    rv_steps 3 code ex room [same, r15]
    refine finish _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only
      decide
    · exact r15
    · exact r8
    · rfl
    · exact r20
    · exact hold.keep (by simp [evalKept, put_apply])
    · exact (ite_eq_left single).symm
  · have same : (word len == 1#64) = false := by
      rw [show len = 0 by omega]
      decide
    rv_steps 2 code ex room [same]
    refine finish _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only
      decide
    · exact r15
    · exact r8
    · rfl
    · exact r20
    · exact hold.keep (by simp [evalKept, put_apply])
    · exact (ite_eq_right single).symm

/-- A full stack goes to the growing insertion. -/
private theorem answerFull (hold : EvalHold E r) (regs : Regs (withinLive out n bit) r)
    (at_ : Appending p E out n n (answerAt bit) ptr len m)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 8498, r, m⟩ fun t => t.mem = m ∧ EvalHold E t.regs ∧
      Regs [(20, third)] t.regs ∧ t.pc = growEntry ∧ t.regs 1 = evalEntry + 11594 ∧
      t.regs 10 = E.vec ∧ t.regs 11 = placeAt out n ∧ t.regs 12 = answerAt bit := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  simp only [Regs, withinLive, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, r25, -⟩ := regs
  have whole := at_.linked
  have stop := at_.stop
  have same : (placeAt out n == out + word (24 * n)) = true := by simp [placeAt]
  have same' : (out + word (24 * n) == placeAt out n) = true := by simp [placeAt]
  have v16 := field_access read even 16#64 8 (by decide) (by decide)
  refine enterSlice answerSlice answerCode 20 whole rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex whole [r9, r8, stop, same, same', bne]
  refine enterSlice growSlice growCode 6 whole rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex whole [r9, r25, r8]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, put_apply, r20], by dsimp only; decide, rfl, rfl, rfl, rfl⟩

/-- The elements are counted after the growing insertion. -/
private theorem answerAfter {cap' : Nat} {out' : Word} (few : n ≤ 4000000) (hold : EvalHold E r)
    (regs : Regs [(20, third)] r) (room : Room p 65776 1744 0 E.sp)
    (at_ : Appending p E out' cap' (n + 1) (answerAt bit) ptr len m)
    (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0) :
    CheckedArrives p ⟨evalEntry + 11594, r, m⟩ fun t => t.mem = m ∧ WithinDone E (n + 1) t := by
  have r20 := regs _ (List.mem_singleton_self _)
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have alt := at_.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := at_.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])
  have last := at_.last
  rw [placeAt] at last
  refine enterSlice growSlice growCode 16 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room []
  refine enterSlice afterSlice afterCode 0 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [hold.all.1, hold.all.2.2.2.1, at_.begin_, last, alt, altEnd, r20,
    elements out' (show n + 1 ≤ 10000000 by omega)]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide, rfl, rfl,
    r20, rfl⟩

/-- operator new returns the block. -/
private theorem answerTaken (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 8550, r, m⟩ fun t =>
      t = ⟨evalEntry + 8550 + 2#64, Btcd.RiscV.put r 15 (r 10), m⟩ := by
  rw [show evalEntry + 8550 + 2#64 = answerSlice.base + 74#64 by decide]
  refine enterSlice answerSlice answerCode 72 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [] 74
  exact ⟨_, .refl, rfl⟩

/-- The code of OP_WITHIN adds the answer. -/
theorem withinAppend (size : len = answerSize bit) (hold : EvalHold E u.regs) (few : n ≤ 4000000)
    (regs : Regs (withinStart out n bit) u.regs) (pc : u.pc = evalEntry + 8478)
    (room : Room p 65776 1744 0 E.sp) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) :
    AppendCode p E out cap n (answerAt bit) ptr len u (evalEntry + 8550) (evalEntry + 8596)
      (evalEntry + 11594) [] [] (withinAsk out n bit len) [] [(20, third)]
      (WithinDone E (n + 1)) := by
  have short : len ≤ 1 := by rw [size]; cases bit <;> decide
  obtain ⟨pcU, r, m⟩ := u
  subst pc
  refine ⟨by decide, by simp [saved, withinAsk], fun words ranges => ?_,
    fun r m linked => answerTaken linked, fun r m b words ranges _ hold regs block byte => ?_,
    fun r m b long => absurd short (by omega), fun full words => ?_,
    fun r m out cap words hold regs => answerAfter few hold regs room words read even⟩
  · refine runThen (answerPicked words.linked hold regs) ?_
    rintro ⟨pc, g, heap⟩ ⟨rfl, holdG, regsG, rfl⟩
    exact answerClear holdG regsG words ranges size
  · simp only [short, ↓reduceIte]
    exact answerStored size few words ranges hold regs block byte
  · subst full
    refine runThen (answerPicked words.linked hold regs) ?_
    rintro ⟨pc, g, heap⟩ ⟨rfl, holdG, regsG, rfl⟩
    exact answerFull holdG regsG words read even

end BtcLean.Impl.ISA.RV64.CoreEval
