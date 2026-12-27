import BtcLean.Impl.ISA.RV64.CoreEvalDropCode

/-!
  # The code of OP_2DROP on RV64

  The handler removes two elements one after the other. The code after the
  second removal ends in the code of OP_DROP.

  Checked claims:
  * If an element is missing the status is 17.
  * The machine steps of both removals, up to the size check of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def dropRaw := isa_region coreRV64EvalScript 2686 22
private def twoRaw := isa_region coreRV64EvalScript 3040 100
private def twoFailRaw := isa_region coreRV64EvalScript 14412 20

private def dropCode := dropRaw.val
private def twoCode := twoRaw.val
private def twoFailCode := twoFailRaw.val

private def dropSlice : Slice := ⟨2686, dropCode, by decide +kernel, _, by decide +kernel,
  dropRaw.property⟩
private def twoSlice : Slice := ⟨3040, twoCode, by decide +kernel, _, by decide +kernel,
  twoRaw.property⟩
private def twoFailSlice : Slice := ⟨14412, twoFailCode, by decide +kernel, _,
  by decide +kernel, twoFailRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head a : Word}
  {r : Nat → Word} {count c : Nat}

/-- OP_2DROP fails if an element is missing. -/
theorem twoDropShort (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (few : count ≤ 1)
    (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 3040, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  have less : ¬24 < 24 * count := by omega
  refine enterSlice twoSlice twoCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, X86.Counts.distance,
    X86.Counts.value (n := 24 * count) (by omega), show (24#64 : Word).toNat = 24 from rfl, less]
  refine enterSlice twoFailSlice twoFailCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_2DROP shortens the stack for the first time. -/
theorem twoDropFirst (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (pos : 0 < count) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 3040, r, m⟩ (Shortened r m vec head a c (evalEntry + 3092)
      fun t => t.pc = evalEntry + 3096 ∧ t.regs 13 = head ∧ t.regs 14 = out) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  obtain ⟨some, -, size⟩ := end_differs at_ small
  have more : 24 < 24 * (count + 1) := by omega
  have other : (out == head + 24#64) = false := BEq.comm.trans some
  refine enterSlice twoSlice twoCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex linked [vecAt, first, last, size, bne, other,
    X86.Counts.value (n := 24 * (count + 1)) (by omega), show (24#64 : Word).toNat = 24 from rfl,
    more]
  by_cases none : a = 0#64
  · rv_steps 2 code ex linked [vecAt, first, last, begin_, none, beq_self_eq_true] 56
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, rfl, rfl⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 3 code ex linked [vecAt, first, last, begin_, full, gap, stop_, X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After the first release both ends of the stack are read again. -/
theorem twoDropBetween (linked : Linked p m)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 3092, r, m⟩ (fun t => t.pc = evalEntry + 3096 ∧
      (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 13 = head ∧ t.regs 14 = out ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  refine enterSlice twoSlice twoCode 52 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [vecAt, first, last] 56
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl⟩

/-- OP_2DROP shortens the stack for the second time. -/
theorem twoDropSecond (linked : Linked p m) (vecAt : r 9 = vec)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0)
    (start : r 14 = out) (ended : r 13 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 3096, r, m⟩ (Shortened r m vec head a c (evalEntry + 3130)
      fun t => t.pc = evalEntry + 3134 ∧ t.regs 15 = head ∧ t.regs 14 = out) := by
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ small
  have other : (out == head + 24#64) = false := BEq.comm.trans some
  refine enterSlice twoSlice twoCode 56 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex linked [vecAt, start, ended, other, bne, begin_, none, beq_self_eq_true] 94
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, rfl, start⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex linked [vecAt, start, ended, other, bne, begin_, full, gap, stop_,
      X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The length is computed, and the rest is the code of OP_DROP. -/
theorem twoDropCounted (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (from_ : r 14 = out) (ended : r 15 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 3134, r, m⟩ (Counted r altHi altLo count m) := by
  have at_ : dropSlice.base + 2796026#64 = thirdAt := by decide
  refine enterSlice twoSlice twoCode 94 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [from_, ended]
  refine enterSlice dropSlice dropCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, alt, altEnd, at_, ratio,
    elements out (show count ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

/-- After the second release both ends of the stack are read again. -/
theorem twoDropBack (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (small : count ≤ 8000512)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 3130, r, m⟩ (Counted r altHi altLo count m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : dropSlice.base + 2796026#64 = thirdAt := by decide
  refine enterSlice twoSlice twoCode 90 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [vecAt, first, last]
  refine enterSlice dropSlice dropCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, alt, altEnd, at_, ratio,
    elements out (show count ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
