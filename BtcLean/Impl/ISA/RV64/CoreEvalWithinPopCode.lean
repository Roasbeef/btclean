import BtcLean.Impl.ISA.RV64.CoreEvalCut
import BtcLean.Impl.ISA.RV64.CoreEvalWithinCode

/-!
  # OP_WITHIN removes its operands on RV64

  Three copies of the code of OP_DROP follow each other. After a release a
  copy reads both ends of the stack again.

  Checked claims:
  * Each copy moves the end of the stack back by one header.
  * The registers for the next copy are the same with and without a
    release.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def popsRaw := isa_region coreRV64EvalScript 8362 116

private def popsCode := popsRaw.val

private def popsSlice : Slice := ⟨8362, popsCode, by decide +kernel, _, by decide +kernel,
  popsRaw.property⟩

variable {p : Permissions} {m : Memory} {vec out head a : Word}
  {r : Nat → Word} {count c : Nat}

/-- The upper bound is removed. -/
theorem withinPopHigh (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 8362, r, m⟩ (Cut withinKept r m vec head a c (evalEntry + 8400)
      fun t => t.pc = evalEntry + 8404 ∧ t.regs 13 = out ∧ t.regs 14 = head) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  have flipped : (out == head + 24#64) = false := (BEq.comm).trans (end_differs at_ small).1
  refine enterSlice popsSlice popsCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex linked [vecAt, first, last, flipped, bne, begin_, none,
      beq_self_eq_true] 42
    refine ⟨_, .refl, rfl, by simp [withinKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, rfl, rfl⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex linked [vecAt, first, last, flipped, bne, begin_, full, gap, stop_,
      X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [withinKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After this release both ends of the stack are read again. -/
theorem withinHighAgain (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 8400, r, m⟩ (fun t => t.pc = evalEntry + 8404 ∧
      t.regs 13 = out ∧ t.regs 14 = head ∧ (∀ j ∈ withinKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  refine enterSlice popsSlice popsCode 38 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [vecAt, first, last] 42
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, by simp [withinKept, evalKept, put_apply], rfl⟩

/-- The lower bound is removed. -/
theorem withinPopLow (linked : Linked p m) (vecAt : r 9 = vec)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (r13 : r 13 = out)
    (r14 : r 14 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 8404, r, m⟩ (Cut withinKept r m vec head a c (evalEntry + 8438)
      fun t => t.pc = evalEntry + 8442 ∧ t.regs 13 = out ∧ t.regs 15 = head) := by
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  have flipped : (out == head + 24#64) = false := (BEq.comm).trans (end_differs at_ small).1
  refine enterSlice popsSlice popsCode 42 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex linked [vecAt, r13, r14, flipped, bne, begin_, none, beq_self_eq_true] 80
    refine ⟨_, .refl, rfl, by simp [withinKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, r13, rfl⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex linked [vecAt, r13, r14, flipped, bne, begin_, full, gap, stop_,
      X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [withinKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The same after the second release. -/
theorem withinLowAgain (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 8438, r, m⟩ (fun t => t.pc = evalEntry + 8442 ∧
      t.regs 13 = out ∧ t.regs 15 = head ∧ (∀ j ∈ withinKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  refine enterSlice popsSlice popsCode 76 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [vecAt, first, last] 80
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, by simp [withinKept, evalKept, put_apply], rfl⟩

/-- The value is removed. -/
theorem withinPopValue (linked : Linked p m) (vecAt : r 9 = vec)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (r13 : r 13 = out)
    (r15 : r 15 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 8442, r, m⟩ (Cut withinKept r m vec head a c (evalEntry + 8476)
      fun t => t.pc = evalEntry + 8478 ∧ t.regs 8 = head) := by
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  have flipped : (out == head + 24#64) = false := (BEq.comm).trans (end_differs at_ small).1
  refine enterSlice popsSlice popsCode 80 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex linked [vecAt, r13, r15, flipped, bne, begin_, none, beq_self_eq_true] 116
    refine ⟨_, .refl, rfl, by simp [withinKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, rfl⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex linked [vecAt, r13, r15, flipped, bne, begin_, full, gap, stop_,
      X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [withinKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The same after the third release. -/
theorem withinValueAgain (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 8476, r, m⟩ (fun t => t.pc = evalEntry + 8478 ∧
      t.regs 8 = head ∧ (∀ j ∈ withinKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  refine enterSlice popsSlice popsCode 114 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [vecAt, last] 116
  exact ⟨_, .refl, by dsimp only; decide, rfl, by simp [withinKept, evalKept, put_apply], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
