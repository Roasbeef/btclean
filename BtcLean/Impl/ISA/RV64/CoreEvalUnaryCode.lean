import BtcLean.Impl.ISA.RV64.CoreEvalCut
import BtcLean.Impl.ISA.RV64.CoreEvalNumberPush

/-!
  # The code of the unary arithmetic opcodes on RV64

  The operation itself is in `CoreEvalUnaryTable`.

  Checked claims:
  * An empty stack gives the status 17. Otherwise the top element is read as
    a number.
  * After the operation the handler removes the operand and pushes the
    result.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def firstRaw := isa_region coreRV64EvalScript 1554 36
private def mainRaw := isa_region coreRV64EvalScript 5250 84
private def missingRaw := isa_region coreRV64EvalScript 14128 20

private def firstCode := firstRaw.val
private def mainCode := mainRaw.val
private def missingCode := missingRaw.val

private def firstSlice : Slice := ⟨1554, firstCode, by decide +kernel, _, by decide +kernel,
  firstRaw.property⟩
private def mainSlice : Slice := ⟨5250, mainCode, by decide +kernel, _, by decide +kernel,
  mainRaw.property⟩
private def missingSlice : Slice := ⟨14128, missingCode, by decide +kernel, _,
  by decide +kernel, missingRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head a : Word}
  {E : EvalCall} {r g : Nat → Word} {count c : Nat}

/-- The unary opcodes fail on an empty stack. -/
theorem unaryNothing (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out) (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 1554, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice firstSlice firstCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, bne, beq_self_eq_true]
  refine enterSlice missingSlice missingCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- Otherwise they read the top element as a number. -/
theorem unaryEnter (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (minimal : readLE m (sp + 104#64) 8 = 0) :
    CheckedArrives p ⟨evalEntry + 1554, r, m⟩ (fun t => t.pc = coreRV64ReadNumberBase ∧
      t.regs 1 = evalEntry + 1590 ∧ t.regs 10 = sp + 240#64 ∧ t.regs 11 = head ∧
      t.regs 12 = 0 ∧ t.regs 13 = 4 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧ t.mem = m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ small
  have back : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  refine enterSlice firstSlice firstCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, vecAt, first, last, some, other, bne, minimal]
  exact ⟨_, .refl, by dsimp only; decide, (by decide : firstSlice.base + 36#64 = _), rfl, back,
    rfl, rfl, by simp [evalKept, put_apply], rfl⟩

/-- The operand is removed. -/
theorem unaryPop (linked : Linked p m) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (writeVec : Span p.writable vec 24) (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 8000511)
    (source : Span p.readable head 24) (headEven : head.toNat % 8 = 0)
    (apart : Apart (vec, 24) (head, 24))
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 5250, r, m⟩ (Cut evalKept r m vec head a c (evalEntry + 5288)
      fun t => t.pc = evalEntry + 5288) := by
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
  refine enterSlice mainSlice mainCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0#64
  · rv_steps 3 code ex linked [vecAt, first, last, flipped, bne, begin_, none,
      beq_self_eq_true] 38
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_left (show (0#64 : Word) = 0 from rfl)]
    dsimp only
    decide
  · have full : (a == 0#64) = false := by simpa using none
    rv_steps 4 code ex linked [vecAt, first, last, flipped, bne, begin_, full, gap, stop_,
      X86.Counts.distance]
    refine ⟨_, .refl, rfl, by simp [evalKept, put_apply], ?_⟩
    rw [ite_eq_right (show ¬a = 0 from none)]
    exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

/-- The push of the result after the first call. -/
private theorem unaryPush (room' : Room p 65776 1744 0 E.sp) (hold : EvalHold E g)
    (slot : g 8 = E.sp + 768#64) :
    PushCode p E 768#64 g (evalEntry + 5298) (evalEntry + 5306) (evalEntry + 460)
      (EvalHold E) := by
  intro w site linked
  have hold := hold.back site
  have at_ := (site.kept 8 (by decide)).trans slot
  obtain ⟨pcW, r, m⟩ := w
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice mainSlice mainCode 48 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [at_, hold.all.2.2.2.1]
  refine ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, top, fun _ _ => rfl⟩,
    rfl, rfl, ?_⟩
  intro x site linked null
  have hold' : EvalHold E x.regs := (hold.keep (by simp [evalKept, put_apply])).back site
  obtain ⟨pcX, r', m'⟩ := x
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice mainSlice mainCode 56 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room' [top, null, bne, beq_self_eq_true]
  exact ⟨_, .refl, by dsimp only; decide, hold'.keep (by simp [evalKept, put_apply]), rfl⟩

/-- The result goes to the first call. -/
theorem unaryStore (linked : Linked p m) (room' : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (value : readLE m (E.sp + 240#64) 8 = a) :
    CheckedArrives p ⟨evalEntry + 5288, r, m⟩ (fun t => ∃ g,
      Calling E.sp g m coreRV64ScriptNumBase (evalEntry + 5298) t ∧
      t.regs 10 = E.sp + 768#64 ∧ t.regs 11 = a ∧
      PushCode p E 768#64 g (evalEntry + 5298) (evalEntry + 5306) (evalEntry + 460)
        (EvalHold E)) := by
  refine enterSlice mainSlice mainCode 38 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [hold.all.1, value]
  exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, hold.all.1, fun _ _ => rfl⟩, rfl, rfl,
    unaryPush room' (hold.keep (by simp [evalKept, put_apply])) rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
