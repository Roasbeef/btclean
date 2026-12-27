import BtcLean.Impl.ISA.RV64.CoreEvalDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalNumberPush

/-!
  # The code of OP_DEPTH and OP_SIZE on RV64

  OP_DEPTH counts the headers of the script stack. OP_SIZE takes the
  distance of two pointers in the last header.

  Checked claims:
  * Each handler passes its number to CScriptNum::serialize, and its vector
    to the function that moves it onto the stack.
  * OP_DEPTH then counts the elements for the size check itself.
  * OP_SIZE on an empty stack stores the status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

private def depthRaw := isa_region coreRV64EvalScript 4842 44
private def againRaw := isa_region coreRV64EvalScript 3884 20
private def sizeRaw := isa_region coreRV64EvalScript 3438 56
private def sizeFailRaw := isa_region coreRV64EvalScript 14168 20

private def depthCode := depthRaw.val
private def againCode := againRaw.val
private def sizeCode := sizeRaw.val
private def sizeFailCode := sizeFailRaw.val

private def depthSlice : Slice := ⟨4842, depthCode, by decide +kernel, _, by decide +kernel,
  depthRaw.property⟩
private def againSlice : Slice := ⟨3884, againCode, by decide +kernel, _, by decide +kernel,
  againRaw.property⟩
private def sizeSlice : Slice := ⟨3438, sizeCode, by decide +kernel, _, by decide +kernel,
  sizeRaw.property⟩
private def sizeFailSlice : Slice := ⟨14168, sizeFailCode, by decide +kernel, _,
  by decide +kernel, sizeFailRaw.property⟩

variable {p : Permissions} {m : Memory} {sp err altHi altLo vec out head a : Word}
  {r g : Nat → Word} {E : EvalCall} {n len : Nat}

/-- The two calls after OP_DEPTH has its number. -/
private theorem depthPush (room' : Room p 65776 1744 0 E.sp) (hold : EvalHold E g)
    (slot : g 8 = E.sp + 624#64) (ratio : g 20 = third) :
    PushCode p E 624#64 g (evalEntry + 4870) (evalEntry + 4878) (evalEntry + 3884)
      (fun q => EvalHold E q ∧ q 20 = third) := by
  intro w site linked
  have hold := hold.back site
  have at_ := (site.kept 8 (by decide)).trans slot
  have ratio := (site.kept 20 (by decide)).trans ratio
  obtain ⟨pcW, r, m⟩ := w
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice depthSlice depthCode 28 linked rfl (by decide) fun code ex => ?_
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
  refine enterSlice depthSlice depthCode 36 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [top, null, beq_self_eq_true]
  exact ⟨_, .refl, by dsimp only; decide,
    ⟨hold'.keep (by simp [evalKept, put_apply]), ratio'⟩, rfl⟩

/-- OP_DEPTH counts the elements. -/
theorem depthEnter (linked : Linked p m) (room' : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = out + word (24 * n))
    (small : n ≤ 8000512) (ratio : readLE m thirdAt 8 = third)
    (ratioRead : DataAccess p.readable thirdAt 8) :
    CheckedArrives p ⟨evalEntry + 4842, r, m⟩ (fun t => ∃ g,
      Calling E.sp g m coreRV64ScriptNumBase (evalEntry + 4870) t ∧
      t.regs 10 = E.sp + 624#64 ∧ t.regs 11 = word n ∧
      PushCode p E 624#64 g (evalEntry + 4870) (evalEntry + 4878) (evalEntry + 3884)
        (fun q => EvalHold E q ∧ q 20 = third)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have at_ : depthSlice.base + 2793870#64 = thirdAt := by decide
  refine enterSlice depthSlice depthCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [hold.all.1, hold.all.2.2.2.1, first, last, at_, ratio,
    elements out (show n ≤ 10000000 by omega)]
  exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, hold.all.1, fun _ _ => rfl⟩, rfl, rfl,
    depthPush room' (hold.keep (by simp [evalKept, put_apply])) rfl rfl⟩

/-- After the push OP_DEPTH counts the elements again. -/
theorem depthCounted (linked : Linked p m) (room' : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (vecAt : r 9 = vec) (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * n))
    (small : n ≤ 8000512) (alt : readLE m (sp + 336#64) 8 = altLo)
    (altEnd : readLE m (sp + 344#64) 8 = altHi) (ratio : r 20 = third) :
    CheckedArrives p ⟨evalEntry + 3884, r, m⟩ (Counted r altHi altLo n m) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  refine enterSlice againSlice againCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [top, vecAt, first, last, alt, altEnd, ratio,
    elements out (show n ≤ 10000000 by omega)]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], rfl, rfl, ratio, rfl, rfl⟩

/-- The two calls after OP_SIZE has its number. -/
private theorem sizePush (room' : Room p 65776 1744 0 E.sp) (hold : EvalHold E g)
    (slot : g 8 = E.sp + 744#64) :
    PushCode p E 744#64 g (evalEntry + 3478) (evalEntry + 3486) (evalEntry + 460)
      (EvalHold E) := by
  intro w site linked
  have hold := hold.back site
  have at_ := (site.kept 8 (by decide)).trans slot
  obtain ⟨pcW, r, m⟩ := w
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice sizeSlice sizeCode 40 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [at_, hold.all.2.2.2.1]
  refine ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, top, fun _ _ => rfl⟩,
    rfl, rfl, ?_⟩
  intro x site linked null
  have hold' : EvalHold E x.regs := (hold.keep (by simp [evalKept, put_apply])).back site
  obtain ⟨pcX, r', m'⟩ := x
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice sizeSlice sizeCode 48 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [top, null, beq_self_eq_true]
  exact ⟨_, .refl, by dsimp only; decide, hold'.keep (by simp [evalKept, put_apply]), rfl⟩

/-- OP_SIZE passes the length of the top element on. -/
theorem sizeEnter (linked : Linked p m) (room' : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (read : Span p.readable E.vec 24) (even : E.vec.toNat % 8 = 0)
    (first : readLE m E.vec 8 = out) (last : readLE m (E.vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * n)) (small : n ≤ 8000511) (source : Span p.readable head 24)
    (headEven : head.toNat % 8 = 0) (begin_ : readLE m head 8 = a)
    (end_ : readLE m (head + 8#64) 8 = a + word len) :
    CheckedArrives p ⟨evalEntry + 3438, r, m⟩ (fun t => ∃ g,
      Calling E.sp g m coreRV64ScriptNumBase (evalEntry + 3478) t ∧
      t.regs 10 = E.sp + 744#64 ∧ t.regs 11 = word len ∧
      PushCode p E 744#64 g (evalEntry + 3478) (evalEntry + 3486) (evalEntry + 460)
        (EvalHold E)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have s8 := field_access source headEven 8#64 8 (by decide) (by decide)
  have s0 := first_access source headEven 8 (by decide) (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ small
  have back : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  have back8 : out + (head + (24#64 + (-out + 18446744073709551600#64))) = head + 8#64 := by
    bv_omega
  refine enterSlice sizeSlice sizeCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room' [hold.all.1, hold.all.2.2.2.1, first, last, some, other, back, back8,
    bne, begin_, end_, X86.Counts.distance]
  exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, rfl, hold.all.1, fun _ _ => rfl⟩, rfl, rfl,
    sizePush room' (hold.keep (by simp [evalKept, put_apply])) rfl⟩

/-- OP_SIZE fails on an empty stack. -/
theorem sizeNothing (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (read : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out) (errAt : r 19 = err)
    (alt : readLE m (sp + 336#64) 8 = altLo) (altEnd : readLE m (sp + 344#64) 8 = altHi)
    (some : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 3438, r, m⟩ (FailedAt r altHi altLo (storeLE 4 m err 17)) := by
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have null : (err == 0#64) = false := by simpa using some
  refine enterSlice sizeSlice sizeCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, vecAt, first, last, bne, beq_self_eq_true]
  refine enterSlice sizeFailSlice sizeFailCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, alt, altEnd, errAt, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
