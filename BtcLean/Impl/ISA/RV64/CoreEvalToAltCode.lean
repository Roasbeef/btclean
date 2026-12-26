import BtcLean.Impl.ISA.RV64.CoreEvalDropCode

/-!
  # The code of OP_TOALTSTACK on RV64

  The handler copies the top element of the main stack to the end of the
  alternative stack. If there is room it builds the copy in place, and else
  it calls the growing insertion. Then it goes to the code that removes the
  top element of the main stack.

  Checked claims:
  * An empty stack gives the status 17.
  * The machine steps between the calls.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def sideRaw := isa_region coreRV64EvalScript 4960 150
private def sideGrowRaw := isa_region coreRV64EvalScript 11346 14
private def sideFailRaw := isa_region coreRV64EvalScript 14854 20
private def removeRaw := isa_region coreRV64EvalScript 2652 30

private def sideCode := sideRaw.val
private def sideGrowCode := sideGrowRaw.val
private def sideFailCode := sideFailRaw.val
private def removeCode := removeRaw.val

private def sideSlice : Slice := ⟨4960, sideCode, by decide +kernel, _, by decide +kernel,
  sideRaw.property⟩
private def sideGrowSlice : Slice := ⟨11346, sideGrowCode, by decide +kernel, _,
  by decide +kernel, sideGrowRaw.property⟩
private def sideFailSlice : Slice := ⟨14854, sideFailCode, by decide +kernel, _,
  by decide +kernel, sideFailRaw.property⟩
private def removeSlice : Slice := ⟨2652, removeCode, by decide +kernel, _,
  by decide +kernel, removeRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head place stop a : Word}
  {r : Nat → Word} {count c : Nat}

/-- OP_TOALTSTACK fails on an empty stack. -/
theorem toAltNothing (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out) (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 4960, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice sideSlice sideCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, bne, beq_self_eq_true]
  refine enterSlice sideFailSlice sideFailCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- The handler finds the top element and the end of the alternative stack. -/
theorem toAltEnter (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64) (at_ : head = out + word (24 * count))
    (small : count ≤ 8000511) (altEnd : readLE m (sp + 344#64) 8 = place)
    (altStop : readLE m (sp + 352#64) 8 = stop) :
    CheckedArrives p ⟨evalEntry + 4960, r, m⟩ (fun t =>
      t.pc = evalEntry + 4990 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      t.regs 8 = head ∧ t.regs 20 = place ∧ t.regs 14 = stop ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have some' : (out == head + 24#64) = false := by rw [Bool.beq_comm]; exact some
  refine enterSlice sideSlice sideCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, vecAt, first, last, some', some, long, bne, altEnd, altStop,
    end_cancels] 30
  refine ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], ?_, rfl, rfl, rfl⟩
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]

/-- Without room the insertion is called. -/
theorem toAltFull (linked : Linked p m) (top : r 2 = sp) (from_ : r 8 = head)
    (at_ : r 20 = place) (full : r 14 = place) :
    CheckedArrives p ⟨evalEntry + 4990, r, m⟩ (fun t =>
      t.pc = growEntry ∧ t.regs 1 = evalEntry + 11356 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      t.regs 10 = sp + 336#64 ∧ t.regs 11 = place ∧ t.regs 12 = head ∧ t.mem = m) := by
  refine enterSlice sideSlice sideCode 30 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex linked [at_, full, bne, beq_self_eq_true]
  refine enterSlice sideGrowSlice sideGrowCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [top, at_, from_]
  exact ⟨_, .refl, by dsimp only; decide, rfl, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl⟩

/-- After the insertion the handler goes on with the main stack. -/
theorem toAltGrown (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 11356, r, m⟩ (fun t => t = ⟨evalEntry + 5102, r, m⟩) := by
  refine enterSlice sideGrowSlice sideGrowCode 10 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked []
  exact ⟨_, .refl, by congr 1⟩

/-- The main stack is not empty, so its top element is removed next. -/
theorem toAltRemove (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 5102, r, m⟩ (Shortened r m vec head a c (evalEntry + 2678)
      fun t => t.pc = evalEntry + 2682 ∧ t.regs 15 = head ∧ t.regs 13 = out) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ small
  have some' : (out == head + 24#64) = false := by rw [Bool.beq_comm]; exact some
  refine enterSlice sideSlice sideCode 142 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [vecAt, first, last, some', bne]
  refine enterSlice removeSlice removeCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 2 code ex linked [vecAt, first, last, begin_, none, beq_self_eq_true]
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, rfl, rfl⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 3 code ex linked [vecAt, first, last, begin_, full, gap, stop_, X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
