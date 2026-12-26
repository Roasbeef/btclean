import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalLoopCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The code of OP_DROP on RV64

  The handler moves the end of the stack back by one header and releases the
  block of the element.

  Checked claims:
  * An empty stack gives the status 17.
  * The machine steps of the removal, up to the size check of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def dropRaw := isa_region coreRV64EvalScript 2640 68
private def dropFailRaw := isa_region coreRV64EvalScript 14228 20

private def dropCode := dropRaw.val
private def dropFailCode := dropFailRaw.val

private def dropSlice : Slice := ⟨2640, dropCode, by decide +kernel, _, by decide +kernel,
  dropRaw.property⟩
private def dropFailSlice : Slice := ⟨14228, dropFailCode, by decide +kernel, _,
  by decide +kernel, dropFailRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head a : Word}
  {r : Nat → Word} {count c : Nat}

/-- The size check of the loop with `count` elements on the main stack. -/
def Counted (r : Nat → Word) (altHi altLo : Word) (count : Nat) (m : Memory) (t : State) : Prop :=
  t.pc = evalEntry + 484 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 25 = altHi ∧
    t.regs 26 = altLo ∧ t.regs 20 = third ∧ t.regs 12 = word count ∧ t.mem = m

/-- The end of the stack moved back by one header. A nonempty element has a
block to release at first. -/
def Shortened (r : Nat → Word) (m : Memory) (vec head a : Word) (c : Nat) (back : Word)
    (Q : State → Prop) (t : State) : Prop :=
  t.mem = storeLE 8 m (vec + 8#64) head ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
    if a = 0 then Q t
    else t.pc = (HeapService.delete).base ∧ t.regs 1 = back ∧ t.regs 10 = a ∧ t.regs 11 = word c

/-- OP_DROP fails on an empty stack. -/
theorem dropNothing (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out) (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 2640, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice dropSlice dropCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, bne, beq_self_eq_true]
  refine enterSlice dropFailSlice dropFailCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_DROP shortens the stack. -/
theorem dropFirst (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 2640, r, m⟩ (Shortened r m vec head a c (evalEntry + 2678)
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
  refine enterSlice dropSlice dropCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex linked [vecAt, first, last, some, bne, begin_, none, beq_self_eq_true] 42
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, rfl, rfl⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex linked [vecAt, first, last, some, bne, begin_, full, gap, stop_,
      X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The elements that are left are counted. -/
theorem dropCounted (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (from_ : r 13 = out) (ended : r 15 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 2682, r, m⟩ (Counted r altHi altLo count m) := by
  have at_ : dropSlice.base + 2796072#64 = thirdAt := by decide
  refine enterSlice dropSlice dropCode 42 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, from_, ended, alt, altEnd, at_, ratio,
    elements out (show count ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

/-- After a release both ends of the stack are read again. -/
theorem dropBack (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 2678, r, m⟩ (Counted r altHi altLo count m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : dropSlice.base + 2796072#64 = thirdAt := by decide
  refine enterSlice dropSlice dropCode 38 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, vecAt, first, last, alt, altEnd, at_, ratio,
    elements out (show count ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
