import BtcLean.Impl.ISA.RV64.CoreEvalCallData
import BtcLean.Impl.ISA.RV64.CoreEvalCode
import BtcLean.Impl.ISA.RV64.CoreEvalPopCode

/-!
  # The exit of EvalScript on RV64

  All paths join at one exit. The function first releases the alternative
  stack, element by element and then the block with its headers. After that
  it releases the block of the last payload, checks the stack guard and
  restores the caller's registers.

  Checked claims:
  * `exitStart`, `exitRow`, `exitNext`, `exitOuter`: each element with a
    block is released with its capacity, and then the outer block.
  * `exitFree`: the block of the payload is the argument of the release call.
  * `exitFrame`: the return value is the register that holds the result, and
    the function returns to its caller.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp old guard back cell : Word} {r g : Nat → Word}
  {room : Nat} {cur stop out : Word}

/-- The release of the alternative stack starts. -/
theorem exitStart (linked : Linked p m) (r25 : r 25 = stop) (r26 : r 26 = cur) :
    CheckedArrives p ⟨evalEntry + 538, r, m⟩ (fun t =>
      t.pc = (if cur = stop then evalEntry + 570 else evalEntry + 542) ∧
      t.regs = r ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 538 = Piece.loop.base + 302 by decide]
  by_cases same : cur = stop
  · have test : (cur == stop) = true := by simpa using same
    rv_steps 1 linked ex linked [r25, r26, test] 334
    simp only [same, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl⟩
  · have test : (cur == stop) = false := by simpa using same
    rv_steps 1 linked ex linked [r25, r26, test] 306
    simp only [same, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl⟩

/-- One element of the alternative stack is released if it has a block. -/
theorem exitRow (linked : Linked p m) (r26 : r 26 = cur) (read : Span p.readable cur 24)
    (even : cur.toNat % 8 = 0)
    (first : readLE m cur 8 = old) (stop : readLE m (cur + 16#64) 8 = old + word room) :
    CheckedArrives p ⟨evalEntry + 542, r, m⟩ (fun t => t.mem = m ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      if old = 0 then t.pc = evalEntry + 562
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 562 ∧ t.regs 10 = old ∧
        t.regs 11 = word room) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 542 = Piece.loop.base + 306 by decide]
  have v0 := first_access read even 8 (by decide) (by decide)
  have v16 := field_access read even 16#64 8 (by decide) (by decide)
  by_cases null : old = 0#64
  · have test : (old == 0#64) = true := by simpa using null
    rv_steps 1 linked ex linked [r26, first, test] 326
    simp only [ite_eq_left null]
    exact ⟨_, .refl, rfl, by simp [saved, put_apply], by dsimp only; decide⟩
  · have test : (old == 0#64) = false := by simpa using null
    rv_steps 2 linked ex linked [r26, first, stop, test, X86.Counts.distance,
      X86.Counts.span] 326
    simp only [ite_eq_right null]
    exact ⟨_, .refl, rfl, by simp [saved, put_apply], by dsimp only [HeapService.base]; decide,
      rfl, rfl, rfl⟩

/-- The release goes on to the next element. After the last one X25 holds
the start of the outer block. -/
theorem exitNext (linked : Linked p m) (room' : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (r25 : r 25 = stop) (r26 : r 26 = cur) (outer : readLE m (sp + 336#64) 8 = out) :
    CheckedArrives p ⟨evalEntry + 562, r, m⟩ (fun t => t.mem = m ∧
      (∀ j ∈ [2, 3, 4, 8], t.regs j = r j) ∧ t.regs 26 = cur + 24#64 ∧
      if cur + 24#64 = stop then t.pc = evalEntry + 570 ∧ t.regs 25 = out
      else t.pc = evalEntry + 542 ∧ t.regs 25 = stop) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 562 = Piece.loop.base + 326 by decide]
  by_cases last : cur + 24#64 = stop
  · have test : (cur + 24#64 != stop) = false := by simpa using last
    rv_steps 2 linked ex room' [top, r25, r26, test, outer] 306 334
    simp only [last, ↓reduceIte]
    exact ⟨_, .refl, rfl, by simp [put_apply], rfl, by dsimp only; decide, rfl⟩
  · have test : (cur + 24#64 != stop) = true := by simpa using last
    rv_steps 1 linked ex room' [top, r25, r26, test] 306 334
    simp only [last, ↓reduceIte]
    exact ⟨_, .refl, rfl, by simp [put_apply], rfl, by dsimp only; decide, r25⟩

/-- The block with the headers of the alternative stack is released. -/
theorem exitOuter (linked : Linked p m) (room' : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (r25 : r 25 = old) (stop : readLE m (sp + 352#64) 8 = old + word room) :
    CheckedArrives p ⟨evalEntry + 570, r, m⟩ (fun t => t.mem = m ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      if old = 0 then t.pc = evalEntry + 590
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 590 ∧ t.regs 10 = old ∧
        t.regs 11 = word room) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 570 = Piece.loop.base + 334 by decide]
  by_cases null : old = 0#64
  · have test : (old == 0#64) = true := by simpa using null
    rv_steps 1 linked ex room' [top, r25, test] 354
    simp only [ite_eq_left null]
    exact ⟨_, .refl, rfl, by simp [saved], by dsimp only; decide⟩
  · have test : (old == 0#64) = false := by simpa using null
    rv_steps 2 linked ex room' [top, r25, stop, test, X86.Counts.distance, X86.Counts.span] 354
    simp only [ite_eq_right null]
    exact ⟨_, .refl, rfl, by simp [saved, put_apply], by dsimp only [HeapService.base]; decide,
      rfl, rfl, rfl⟩

/-- The payload is released if it has a block. -/
theorem exitFree (linked : Linked p m) (room' : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (first : readLE m (sp + 312#64) 8 = old)
    (stop : readLE m (sp + 328#64) 8 = old + word room) :
    CheckedArrives p ⟨evalEntry + 590, r, m⟩ (fun t => t.mem = m ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      if old = 0 then t.pc = evalEntry + 606
      else t.pc = (HeapService.delete).base ∧ t.regs 1 = evalEntry + 606 ∧ t.regs 10 = old ∧
        t.regs 11 = word room) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 590 = Piece.loop.base + 354 by decide]
  by_cases null : old = 0#64
  · have test : (old == 0#64) = true := by simpa using null
    rv_steps 1 linked ex room' [top, first, test] 370
    simp only [ite_eq_left null]
    exact ⟨_, .refl, rfl, by simp [saved, put_apply], by dsimp only; decide⟩
  · have test : (old == 0#64) = false := by simpa using null
    rv_steps 2 linked ex room' [top, first, stop, test, X86.Counts.distance, X86.Counts.span] 370
    simp only [ite_eq_right null]
    exact ⟨_, .refl, rfl, by simp [saved, put_apply], by dsimp only [HeapService.base]; decide,
      rfl, rfl, rfl⟩

/-- The guard and the saved registers. -/
def savedCells (E : EvalCall) : List (Word × Nat × Word) :=
  [(1624#64, 8, E.guard), (1640#64, 8, E.g 27), (1648#64, 8, E.g 26), (1656#64, 8, E.g 25),
    (1664#64, 8, E.g 24), (1672#64, 8, E.g 23), (1680#64, 8, E.g 22), (1688#64, 8, E.g 21),
    (1696#64, 8, E.g 20), (1704#64, 8, E.g 19), (1712#64, 8, E.g 18), (1720#64, 8, E.g 9),
    (1728#64, 8, E.g 8), (1736#64, 8, E.back)]

/-- They are among the constant local variables. -/
theorem savedCells_sub {E : EvalCall} : ∀ v ∈ savedCells E, v ∈ E.cells := by
  intro v mem
  simp only [savedCells, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [EvalCall.cells, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- The epilogue checks the stack guard, restores the caller's registers and
returns. -/
theorem exitFrame {E : EvalCall} (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (top : r 2 = E.sp) (global : r 3 = E.g 3) (thread : r 4 = E.g 4)
    (seen : GuardSeen p m (E.sp - BitVec.ofNat 64 65776) 67520 cell E.guard)
    (saves : Cells m E.sp (savedCells E)) (even : E.back.toNat % 2 = 0) :
    CheckedArrives p ⟨evalEntry + 606, r, m⟩ (fun t =>
      CallSite (E.sp + 1744#64) E.g E.back t ∧ t.mem = m ∧ t.regs 10 = r 8) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 606 = Piece.loop.base + 370 by decide]
  have at_ : Piece.loop.base + 7059804#64 = guardSlot := by decide
  have s1 := seen.slotRead
  have s2 := seen.read
  simp only [Cells, savedCells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at saves
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := saves
  rv_steps 1 linked ex room [top, at_, seen.slot, seen.value, c0, beq_self_eq_true] 394
  rv_steps 1 linked ex room [top, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, global, thread]⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
