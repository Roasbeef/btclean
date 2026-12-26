import BtcLean.Impl.ISA.CoreOpcodeImages
import BtcLean.Impl.ISA.RV64.CoreEvalDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalUnaryTable

/-!
  # OP_WITHIN reads its operands on RV64

  Checked claims:
  * A stack with fewer than three elements gives the status 17.
  * Otherwise the three elements are read as numbers.
  * x26 then says whether the value is at least the lower bound and below
    the upper bound.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def firstRaw := isa_region coreRV64EvalScript 2978 46
private def readsRaw := isa_region coreRV64EvalScript 8102 40
private def testRaw := isa_region coreRV64EvalScript 8298 64
private def missingRaw := isa_region coreRV64EvalScript 14208 20

private def firstCode := firstRaw.val
private def readsCode := readsRaw.val
private def testCode := testRaw.val
private def missingCode := missingRaw.val

private def firstSlice : Slice := ⟨2978, firstCode, by decide +kernel, _, by decide +kernel,
  firstRaw.property⟩
private def readsSlice : Slice := ⟨8102, readsCode, by decide +kernel, _, by decide +kernel,
  readsRaw.property⟩
private def testSlice : Slice := ⟨8298, testCode, by decide +kernel, _, by decide +kernel,
  testRaw.property⟩
private def missingSlice : Slice := ⟨14208, missingCode, by decide +kernel, _,
  by decide +kernel, missingRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head : Word}
  {r : Nat → Word} {count : Nat} {x low high : Int}

/-- The registers that the handler keeps: the factor of the element count and
the answer. -/
def withinKept : List Nat := evalKept ++ [20, 26]

/-- OP_WITHIN fails on a short stack. -/
theorem withinShort (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (few : count ≤ 2)
    (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 2978, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  have less : ¬48 < 24 * count := by omega
  have at_ : firstSlice.base + 2795734#64 = thirdAt := by decide
  refine enterSlice firstSlice firstCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, at_, ratio, X86.Counts.distance,
    X86.Counts.value (n := 24 * count) (by omega), show (48#64 : Word).toNat = 48 from rfl, less]
  refine enterSlice missingSlice missingCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- The element count from the size in bytes. -/
theorem bytes_count (small : count ≤ 10000000) :
    (word (24 * count)).sshiftRight 3 * third = word count := by
  simpa using elements 0 small

/-- The index of an operand is in the stack. -/
theorem index_back (count back : Nat) {x : Word} (same : word back + x = 0) :
    word (count + back) + x = word count := by
  rw [← X86.Counts.add, BitVec.add_assoc, same]
  exact BitVec.add_zero _

/-- Otherwise it reads the value. -/
theorem withinEnter (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 3))) (small : count ≤ 8000000)
    (minimal : readLE m (sp + 104#64) 8 = 0)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 2978, r, m⟩ (fun t => t.pc = coreRV64ReadNumberBase ∧
      t.regs 1 = evalEntry + 8120 ∧ t.regs 10 = sp + 264#64 ∧
      t.regs 11 = out + word (24 * count) ∧ t.regs 12 = 0 ∧ t.regs 13 = 4 ∧
      (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 20 = third ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : firstSlice.base + 2795734#64 = thirdAt := by decide
  have more : 48 < 24 * (count + 3) := by omega
  have whole := linked
  refine enterSlice firstSlice firstCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, vecAt, first, last, at_, ratio, X86.Counts.distance,
    X86.Counts.value (n := 24 * (count + 3)) (by omega), show (48#64 : Word).toNat = 48 from rfl,
    more, bytes_count (show count + 3 ≤ 10000000 by omega),
    index_back count 3 (x := 18446744073709551613#64) (by decide),
    X86.Counts.value (n := count) (by omega), X86.Counts.value (n := count + 3) (by omega),
    show ¬count + 3 ≤ count by omega]
  refine enterSlice readsSlice readsCode 0 whole rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, minimal]
  refine ⟨_, .refl, by dsimp only; decide, (by decide : readsSlice.base + 18#64 = _), rfl, ?_,
    rfl, rfl, by simp [evalKept, put_apply], rfl, rfl⟩
  refine congrArg (out + ·) ?_
  exact index_back (24 * count) 72 (by decide)

/-- Then it reads the lower bound. -/
theorem withinSecond (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 3))) (small : count ≤ 8000000)
    (minimal : readLE m (sp + 104#64) 8 = 0) (ratio : r 20 = third) :
    CheckedArrives p ⟨evalEntry + 8120, r, m⟩ (fun t => t.pc = coreRV64ReadNumberBase ∧
      t.regs 1 = evalEntry + 8316 ∧ t.regs 10 = sp + 272#64 ∧
      t.regs 11 = out + word (24 * (count + 1)) ∧ t.regs 12 = 0 ∧ t.regs 13 = 4 ∧
      (∀ j ∈ withinKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have whole := linked
  refine enterSlice readsSlice readsCode 18 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, vecAt, first, last, ratio, X86.Counts.distance,
    bytes_count (show count + 3 ≤ 10000000 by omega),
    index_back (count + 1) 2 (x := 18446744073709551614#64) (by decide),
    X86.Counts.value (n := count + 1) (by omega), X86.Counts.value (n := count + 3) (by omega),
    show count + 1 < count + 3 by omega]
  refine enterSlice testSlice testCode 0 whole rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, minimal]
  refine ⟨_, .refl, by dsimp only; decide, (by decide : testSlice.base + 18#64 = _), rfl, ?_,
    rfl, rfl, by simp [withinKept, evalKept, put_apply], rfl⟩
  refine congrArg (out + ·) ?_
  exact index_back (24 * (count + 1)) 48 (by decide)

/-- At last it reads the upper bound. -/
theorem withinThird (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (minimal : readLE m (sp + 104#64) 8 = 0) :
    CheckedArrives p ⟨evalEntry + 8316, r, m⟩ (fun t => t.pc = coreRV64ReadNumberBase ∧
      t.regs 1 = evalEntry + 8346 ∧ t.regs 10 = sp + 280#64 ∧ t.regs 11 = head ∧
      t.regs 12 = 0 ∧ t.regs 13 = 4 ∧ (∀ j ∈ withinKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ small
  have back : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  refine enterSlice testSlice testCode 18 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, some, bne, minimal]
  exact ⟨_, .refl, by dsimp only; decide, (by decide : testSlice.base + 48#64 = _), rfl, back,
    rfl, rfl, by simp [withinKept, evalKept, put_apply], rfl⟩

/-- The comparison of the value with both bounds. -/
theorem withinCompare (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (slotX : readLE m (sp + 264#64) 8 = BitVec.ofInt 64 x)
    (slotL : readLE m (sp + 272#64) 8 = BitVec.ofInt 64 low)
    (slotH : readLE m (sp + 280#64) 8 = BitVec.ofInt 64 high) (smallX : x.natAbs < 2 ^ 31)
    (smallL : low.natAbs < 2 ^ 31) (smallH : high.natAbs < 2 ^ 31) :
    CheckedArrives p ⟨evalEntry + 8346, r, m⟩ (fun t => t.pc = evalEntry + 8362 ∧
      (∀ j ∈ 20 :: evalKept, t.regs j = r j) ∧
      t.regs 26 = (if decide (low ≤ x ∧ x < high) = true then 1 else 0) ∧ t.mem = m) := by
  have valueX := operand_toInt (v := x) (by omega)
  have valueL := operand_toInt (v := low) (by omega)
  have valueH := operand_toInt (v := high) (by omega)
  refine enterSlice testSlice testCode 48 linked rfl (by decide) fun code ex => ?_
  by_cases less : x < low
  · rv_steps 1 code ex room [top, slotX, slotL, valueX, valueL, decide_eq_true less]
    refine ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], ?_, rfl⟩
    rw [decide_eq_false (by omega)]
    rfl
  · rv_steps 2 code ex room [top, slotX, slotL, slotH, valueX, valueL, valueH,
      decide_eq_false less] 64
    have same : (x < high) = (decide (low ≤ x ∧ x < high) = true) := by
      rw [decide_eq_true_iff]
      exact propext ⟨fun below => ⟨not_lt.mp less, below⟩, fun both => both.2⟩
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply],
      if_congr (iff_of_eq same) rfl rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
