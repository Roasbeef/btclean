import BtcLean.Impl.ISA.RV64.CoreEvalHelperPush

/-!
  # The entry of the push function on RV64

  The function saves the registers and compares the end of the headers with
  the end of their block. The two cases continue at different places.

  Checked claims:
  * `pushSpill`: the caller's registers and the guard are in the frame.
  * `pushAsk`: with room for a header the next one is cleared, and the
    function requests a block for the contents.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {cell back guard vec sp place item ptr stop : Word}
  {r g : Nat → Word} {len : Nat}

/-- The table entry of the stack guard, relative to the function. -/
private theorem pushGuard : coreRV64StackPushBase + 7484032#64 = guardSlot := by decide

/-- The function saves the registers and tests for room. -/
theorem pushSpill (helpers : StackHelpers p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp) (at_ : r 10 = vec) (from_ : r 11 = item) (link : r 1 = back)
    (read : Span p.readable vec 24) (level : vec.toNat % 8 = 0)
    (away : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (end_ : readLE m (vec + 16#64) 8 = stop) :
    CheckedArrives p ⟨coreRV64StackPushBase, r, m⟩ (fun t =>
      t.pc = (if place = stop then coreRV64StackPushBase + 188 else coreRV64StackPushBase + 52) ∧
      Changes (spots sp pushSlots) m t.mem ∧ Slots t.mem sp (pushSaved r guard back) ∧
      Regs (pushLive r sp place vec cell item) t.regs ∧ t.regs 10 = vec ∧ t.regs 11 = item ∧
      ∀ j ∈ [19, 20, 21, 23, 24, 25], t.regs j = r j) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreRV64StackPushBase = coreRV64StackPushBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  have r8 := field_access read level 8#64 8 (by decide) (by decide)
  have r16 := field_access read level 16#64 8 (by decide) (by decide)
  have v8 := away.field 8 8 (by decide)
  have v16 := away.field 16 8 (by decide)
  rv_steps 13 linked ex room' [top, pushGuard, at_, from_, last, end_, link, seen.slot, seen.value,
    StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, StackReads.foreign v8,
    StackReads.foreign v16] 52 188
  generalize hm : storeLE 8 _ (sp + 18446744073709551512#64) guard = heap
  have keep : Changes (spots sp pushSlots) m heap := by
    rw [← hm]
    unfold pushSlots
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
  have saves : Slots heap sp (pushSaved r guard back) := by
    rw [← hm]
    simp only [Slots, pushSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [link]
  refine ⟨_, .refl, ?_, keep, saves, by simp [Regs, pushLive, put_apply],
    by simp [put_apply, at_], by simp [put_apply, from_], by simp [put_apply]⟩
  by_cases eq : place = stop
  · simp [eq]
  · simp [eq]

/-- The next header is cleared, and the function requests a block. -/
theorem pushAsk (helpers : StackHelpers p m) (hold : Regs (pushLive g sp place vec cell item) r)
    (from_ : r 11 = item) (write : Span p.writable place 24) (levelPlace : place.toNat % 8 = 0)
    (source : Span p.readable item 24) (levelItem : item.toNat % 8 = 0)
    (begin_ : readLE m item 8 = ptr) (sourceEnd : readLE m (item + 8#64) 8 = ptr + word len)
    (short : len ≤ 520) :
    CheckedArrives p ⟨coreRV64StackPushBase + 52, r, m⟩ (fun t =>
      Changes [(place, 24)] m t.mem ∧ Regs (pushLive g sp place vec cell item) t.regs ∧
      if len = 0 then t.pc = coreRV64StackPushBase + 92 ∧ t.regs 15 = 0 ∧ t.regs 19 = 0
      else t.pc = HeapService.new.base ∧ t.regs 1 = coreRV64StackPushBase + 90 ∧
        t.regs 10 = word len ∧ t.regs 19 = word len) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r22, r26, r27⟩ := pushLive_all hold
  have w8 := field_access write levelPlace 8#64 8 (by decide) (by decide)
  have w16 := field_access write levelPlace 16#64 8 (by decide) (by decide)
  have w0 := first_access write levelPlace 8 (by decide) (by decide)
  have s8 := field_access source levelItem 8#64 8 (by decide) (by decide)
  have s0 := first_access source levelItem 8 (by decide) (by decide)
  rv_steps 3 linked ex w0 [r8, from_, begin_, sourceEnd, X86.Counts.distance]
  have built : Changes [(place, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m place 0#64)
      (place + 8#64) 0#64) (place + 16#64) 0#64) := by rv_fields
  by_cases none : len = 0
  · subst none
    have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
    rv_steps 2 linked ex w0 [r8, from_, begin_, sourceEnd, zero, BitVec.sub_self,
      beq_self_eq_true] 92
    refine ⟨_, .refl, built, ?_, rfl, rfl, rfl⟩
    simp [Regs, pushLive, put_apply, *]
  · have differ := X86.Counts.differ ptr (n := len) (by omega) (by omega)
    have plus := signedMinus (n := len) (by omega)
    rv_steps 3 linked ex w0 [r8, from_, begin_, sourceEnd, X86.Counts.distance, differ, plus]
    refine ⟨_, .refl, built, ?_, ?_⟩
    · simp [Regs, pushLive, put_apply, *]
    · simp only [none, ↓reduceIte]
      exact ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
