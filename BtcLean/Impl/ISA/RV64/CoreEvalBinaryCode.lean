import BtcLean.Impl.ISA.RV64.CoreEvalCut
import BtcLean.Impl.ISA.RV64.CoreEvalNumberPush

/-!
  # The code of the binary arithmetic opcodes on RV64

  The operation itself is in `CoreEvalBinaryTable`.

  Checked claims:
  * A stack with fewer than two elements gives the status 17.
  * Otherwise both elements are read as numbers.
  * After the operation the handler removes both operands and pushes the
    result.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def frontRaw := isa_region coreRV64EvalScript 1460 44
private def readsRaw := isa_region coreRV64EvalScript 6692 48
private def bodyRaw := isa_region coreRV64EvalScript 6792 114
private def missingRaw := isa_region coreRV64EvalScript 14022 20

private def frontCode := frontRaw.val
private def readsCode := readsRaw.val
private def bodyCode := bodyRaw.val
private def missingCode := missingRaw.val

private def frontSlice : Slice := ⟨1460, frontCode, by decide +kernel, _, by decide +kernel,
  frontRaw.property⟩
private def readsSlice : Slice := ⟨6692, readsCode, by decide +kernel, _, by decide +kernel,
  readsRaw.property⟩
private def bodySlice : Slice := ⟨6792, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def missingSlice : Slice := ⟨14022, missingCode, by decide +kernel, _,
  by decide +kernel, missingRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head a x : Word}
  {E : EvalCall} {r g : Nat → Word} {count c : Nat}

/-- The registers that the handler keeps while it removes the operands: the
factor of the element count and the result. -/
def binaryKept : List Nat := evalKept ++ [20, 25]

/-- The binary opcodes fail on a short stack. -/
theorem binaryShort (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * count)) (few : count ≤ 1)
    (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 1460, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  have less : ¬24 < 24 * count := by omega
  have at_ : frontSlice.base + 2797252#64 = thirdAt := by decide
  refine enterSlice frontSlice frontCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, at_, ratio, X86.Counts.distance,
    X86.Counts.value (n := 24 * count) (by omega), show (24#64 : Word).toNat = 24 from rfl, less]
  refine enterSlice missingSlice missingCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- The element count from the size in bytes. -/
private theorem counted (small : count ≤ 10000000) :
    (word (24 * count)).sshiftRight 3 * third = word count := by
  simpa using elements 0 small

/-- The index of the lower operand is in the stack. -/
private theorem lower_index (count : Nat) :
    word (count + 2) + 18446744073709551614#64 = word count := by
  rw [← X86.Counts.add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- Otherwise they read the lower element as a number. -/
theorem binaryEnter (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 2))) (small : count ≤ 8000000)
    (minimal : readLE m (sp + 104#64) 8 = 0)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 1460, r, m⟩ (fun t => t.pc = coreRV64ReadNumberBase ∧
      t.regs 1 = evalEntry + 6710 ∧ t.regs 10 = sp + 248#64 ∧
      t.regs 11 = out + word (24 * count) ∧ t.regs 12 = 0 ∧ t.regs 13 = 4 ∧
      (∀ j ∈ evalKept, t.regs j = r j) ∧ t.regs 20 = third ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : frontSlice.base + 2797252#64 = thirdAt := by decide
  have more : 24 < 24 * (count + 2) := by omega
  have whole := linked
  refine enterSlice frontSlice frontCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, vecAt, first, last, at_, ratio, X86.Counts.distance,
    X86.Counts.value (n := 24 * (count + 2)) (by omega), show (24#64 : Word).toNat = 24 from rfl,
    more, counted (show count + 2 ≤ 10000000 by omega), lower_index count,
    X86.Counts.value (n := count) (by omega), X86.Counts.value (n := count + 2) (by omega),
    show ¬count + 2 ≤ count by omega]
  refine enterSlice readsSlice readsCode 0 whole rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, minimal]
  refine ⟨_, .refl, by dsimp only; decide, (by decide : readsSlice.base + 18#64 = _), rfl, ?_,
    rfl, rfl, by simp [evalKept, put_apply], rfl, rfl⟩
  refine congrArg (out + ·) ?_
  rw [show 24 * (count + 2) = 24 * count + 48 from rfl, ← X86.Counts.add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- After that they read the upper element. -/
theorem binaryNext (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (minimal : readLE m (sp + 104#64) 8 = 0) :
    CheckedArrives p ⟨evalEntry + 6710, r, m⟩ (fun t => t.pc = coreRV64ReadNumberBase ∧
      t.regs 1 = evalEntry + 6740 ∧ t.regs 10 = sp + 256#64 ∧ t.regs 11 = head ∧
      t.regs 12 = 0 ∧ t.regs 13 = 4 ∧ (∀ j ∈ binaryKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ small
  have back : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  refine enterSlice readsSlice readsCode 18 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, some, bne, minimal]
  exact ⟨_, .refl, by dsimp only; decide, (by decide : readsSlice.base + 48#64 = _), rfl, back,
    rfl, rfl, by simp [binaryKept, evalKept, put_apply], rfl⟩

/-- The upper operand is removed. -/
theorem binaryPop (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 6792, r, m⟩ (Cut binaryKept r m vec head a c (evalEntry + 6830)
      fun t => t.pc = evalEntry + 6834 ∧ t.regs 13 = out ∧ t.regs 15 = head) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ small
  have flipped : (out == head + 24#64) = false := (BEq.comm).trans some
  refine enterSlice bodySlice bodyCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex linked [vecAt, first, last, flipped, bne, begin_, none,
      beq_self_eq_true] 42
    refine ⟨_, .refl, rfl, by simp [binaryKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    exact ⟨by dsimp only; decide, rfl, rfl⟩
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex linked [vecAt, first, last, flipped, bne, begin_, full, gap, stop_,
      X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [binaryKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- After a release both ends of the stack are read again. -/
theorem binaryAgain (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head) :
    CheckedArrives p ⟨evalEntry + 6830, r, m⟩ (fun t => t.pc = evalEntry + 6834 ∧
      t.regs 13 = out ∧ t.regs 15 = head ∧ (∀ j ∈ binaryKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  refine enterSlice bodySlice bodyCode 38 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [vecAt, first, last] 42
  exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, by simp [binaryKept, evalKept, put_apply], rfl⟩

/-- The lower operand is removed. -/
theorem binaryPopLower (linked : Linked p m) (vecAt : r 9 = vec)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (r13 : r 13 = out)
    (r15 : r 15 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 6834, r, m⟩ (Cut binaryKept r m vec head a c (evalEntry + 6868)
      fun t => t.pc = evalEntry + 6868) := by
  have w8 := field_access writeVec even 8#64 8 (by decide) (by decide)
  have s16 := field_access source headEven 16#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  have gap (h : Memory) (v : Word) :
      readLE (storeLE 8 h (vec + 8#64) v) (head + 16#64) 8 = readLE h (head + 16#64) 8 :=
    apart.fields (k := 8) (n := 8) 8#64 16#64 (by decide) (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ small
  have flipped : (out == head + 24#64) = false := (BEq.comm).trans some
  refine enterSlice bodySlice bodyCode 42 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex linked [vecAt, r13, r15, flipped, bne, begin_, none, beq_self_eq_true] 76
    refine ⟨_, .refl, rfl, by simp [binaryKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    dsimp only
    decide
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex linked [vecAt, r13, r15, flipped, bne, begin_, full, gap, stop_,
      X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [binaryKept, evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The push of the result after the first call. -/
private theorem binaryPush (room' : Room p 65776 1744 0 E.sp) (hold : EvalHold E g)
    (slot : g 8 = E.sp + 792#64) (ratio : g 20 = third) :
    PushCode p E 792#64 g (evalEntry + 6878) (evalEntry + 6886) (evalEntry + 6906)
      (fun q => EvalHold E q ∧ q 20 = third) := by
  intro w site linked
  have hold := hold.back site
  have at_ := (site.kept 8 (by decide)).trans slot
  have ratio := (site.kept 20 (by decide)).trans ratio
  obtain ⟨pcW, r, m⟩ := w
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice bodySlice bodyCode 86 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [at_, hold.all.2.2.2.1]
  refine ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, top, fun _ _ => rfl⟩,
    rfl, rfl, ?_⟩
  intro x site linked null
  have hold' : EvalHold E x.regs := (hold.keep (by simp [evalKept, put_apply])).back site
  have ratio' : x.regs 20 = third := (site.kept 20 (by decide)).trans ratio
  obtain ⟨pcX, r', m'⟩ := x
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice bodySlice bodyCode 94 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [top, null, beq_self_eq_true]
  exact ⟨_, .refl, by dsimp only; decide,
    ⟨hold'.keep (by simp [evalKept, put_apply]), ratio'⟩, rfl⟩

/-- The result goes to the first call. -/
theorem binaryStore (linked : Linked p m) (room' : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (value : r 25 = x) (ratio : r 20 = third) :
    CheckedArrives p ⟨evalEntry + 6868, r, m⟩ (fun t => ∃ g,
      Calling E.sp g m coreRV64ScriptNumBase (evalEntry + 6878) t ∧
      t.regs 10 = E.sp + 792#64 ∧ t.regs 11 = x ∧
      PushCode p E 792#64 g (evalEntry + 6878) (evalEntry + 6886) (evalEntry + 6906)
        (fun q => EvalHold E q ∧ q 20 = third)) := by
  refine enterSlice bodySlice bodyCode 76 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [hold.all.1, value]
  exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, hold.all.1, fun _ _ => rfl⟩, rfl, rfl,
    binaryPush room' (hold.keep (by simp [evalKept, put_apply])) rfl ratio⟩

end BtcLean.Impl.ISA.RV64.CoreEval
