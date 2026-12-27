import BtcLean.Impl.ISA.RV64.CoreEvalDropCode

/-!
  # The code of OP_FROMALTSTACK on RV64

  The handler copies the top element of the alternative stack to the end of
  the main stack. If there is room it builds the copy in place, and else it
  calls the growing insertion. Then it removes the element from the
  alternative stack and releases its block.

  Checked claims:
  * An empty alternative stack gives the status 18.
  * The machine steps before the copy, around the insertion and after the
    copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open X86 (StackReads.foreign)

set_option maxRecDepth 65536

private def backRaw := isa_region coreRV64EvalScript 3140 198
private def backGrowRaw := isa_region coreRV64EvalScript 11366 18
private def backFailRaw := isa_region coreRV64EvalScript 14248 18

private def backCode := backRaw.val
private def backGrowCode := backGrowRaw.val
private def backFailCode := backFailRaw.val

private def backSlice : Slice := ⟨3140, backCode, by decide +kernel, _, by decide +kernel,
  backRaw.property⟩
private def backGrowSlice : Slice := ⟨11366, backGrowCode, by decide +kernel, _,
  by decide +kernel, backGrowRaw.property⟩
private def backFailSlice : Slice := ⟨14248, backFailCode, by decide +kernel, _,
  by decide +kernel, backFailRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head place stop a : Word}
  {r : Nat → Word} {count c : Nat}

/-- OP_FROMALTSTACK fails on an empty alternative stack. -/
theorem fromAltNothing (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (errAt : r 19 = err) (alt : readLE m (sp + 336#64) 8 = altLo)
    (altEnd : readLE m (sp + 344#64) 8 = altLo) (some : err ≠ 0)
    (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 3140, r, m⟩ (fun t => t.pc = evalEntry + 570 ∧
      (∀ j ∈ [2, 3, 4], t.regs j = r j) ∧ t.regs 25 = altLo ∧ t.regs 26 = altLo ∧ t.regs 8 = 0 ∧
      t.mem = storeLE 4 m err 18) := by
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice backSlice backCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, alt, altEnd, bne, beq_self_eq_true]
  refine enterSlice backFailSlice backFailCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- The handler finds the top element and the end of the main stack. -/
theorem fromAltEnter (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (last : readLE m (vec + 8#64) 8 = place) (cap : readLE m (vec + 16#64) 8 = stop)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = head + 24#64)
    (at_ : head = altLo + word (24 * count)) (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 3140, r, m⟩ (fun t =>
      t.pc = evalEntry + 3174 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 13 = head + 24#64 ∧
      t.regs 26 = altLo ∧ t.regs 8 = head ∧ t.regs 20 = place ∧ t.regs 14 = stop ∧
      t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r16 := field_access read even 16#64 8 (by decide) (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have some' : (altLo == head + 24#64) = false := by rw [Bool.beq_comm]; exact some
  refine enterSlice backSlice backCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, vecAt, last, cap, some', some, long, bne, alt, altEnd,
    end_cancels] 34
  refine ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, ?_, rfl, rfl,
    rfl⟩
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]

/-- Without room the insertion is called. -/
theorem fromAltFull (linked : Linked p m) (vecAt : r 9 = vec) (from_ : r 8 = head)
    (at_ : r 20 = place) (full : r 14 = place) :
    CheckedArrives p ⟨evalEntry + 3174, r, m⟩ (fun t =>
      t.pc = growEntry ∧ t.regs 1 = evalEntry + 11376 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      t.regs 10 = vec ∧ t.regs 11 = place ∧ t.regs 12 = head ∧ t.mem = m) := by
  refine enterSlice backSlice backCode 34 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex linked [at_, full, bne, beq_self_eq_true]
  refine enterSlice backGrowSlice backGrowCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [vecAt, at_, from_]
  exact ⟨_, .refl, by dsimp only; decide, rfl, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl⟩

/-- After the insertion both ends of the alternative stack are read again. -/
theorem fromAltGrown (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 11376, r, m⟩ (fun t =>
      t.pc = evalEntry + 3294 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 13 = altHi ∧
      t.regs 26 = altLo ∧ t.mem = m) := by
  refine enterSlice backGrowSlice backGrowCode 10 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, alt, altEnd]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩

/-- The alternative stack ends one header earlier. The code releases the block
of the element if it has one. -/
theorem fromAltPop (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (altEnd : r 13 = head + 24#64) (alt : r 26 = altLo) (at_ : head = altLo + word (24 * count))
    (small : count ≤ 8000511) (source : Span p.readable head 24) (even : head.toNat % 8 = 0)
    (away : Apart (sp - BitVec.ofNat 64 65776, 67520) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 3294, r, m⟩ (fun t =>
      t.mem = storeLE 8 m (sp + 344#64) head ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      if a = 0 then t.pc = evalEntry + 806 ∧ t.regs 25 = head ∧ t.regs 26 = altLo
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 3330 ∧ t.regs 10 = a ∧
        t.regs 11 = word c) := by
  have s0 := first_access source even 8 (by decide) (by decide)
  have s16 := field_access source even 16#64 8 (by decide) (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ small
  have low : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 head 24 := away.reads
  have far := low.field 16 8 (by decide)
  refine enterSlice backSlice backCode 154 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex room [top, altEnd, alt, some, bne, begin_, none, beq_self_eq_true]
    exact ⟨_, .refl, rfl, by simp [evalKept, put_apply], by dsimp only; decide, rfl, alt⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex room [top, altEnd, alt, some, bne, begin_, full, StackReads.foreign far,
      stop_, X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0#64 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After the release both ends of the alternative stack are read again. -/
theorem fromAltFreed (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 3330, r, m⟩ (fun t =>
      t.pc = evalEntry + 806 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 25 = altHi ∧
      t.regs 26 = altLo ∧ t.mem = m) := by
  refine enterSlice backSlice backCode 190 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, alt, altEnd]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
