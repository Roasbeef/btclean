import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalGrowItem
import BtcLean.Impl.ISA.RV64.CoreEvalPopped
import BtcLean.Impl.ISA.RV64.CoreGuard

/-!
  # The function popstack on RV64

  Several handlers remove the top element by a call. The function saves
  three registers that it does not use. An element with a block ends with a
  jump to operator delete.

  Checked claims:
  * `Stage.popCallWith`: after the call the stack has one element less, and the
    slots of the handler are the same.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign StackReads.beyond)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out back head a guard vec sp : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n c room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow} {vals : List (Nat × Word)} {u : State}
  {post : State → Prop} {r : Nat → Word}

/-- The frame of popstack below the stack pointer of the handler. -/
def helperPopSlots : List (Word × Nat) :=
  [(18446744073709551576#64, 8), (18446744073709551592#64, 24)]

/-- The table entry of the stack guard, relative to the function. -/
private theorem popGuard : coreRV64PopStackBase + 7065048#64 = guardSlot := by decide

/-- The machine steps of popstack. -/
private theorem popBody (linked : Linked p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp) (at_ : r 10 = vec) (link : r 1 = back) (even : back.toNat % 2 = 0)
    (read : Span p.readable vec 24) (write : Span p.writable vec 24) (level : vec.toNat % 8 = 0)
    (away : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24)
    (guardVec : DisjointRead (vec + 8#64) 8 cell 8)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (some : out ≠ head + 24#64) (source : Span p.readable head 24) (levelHead : head.toNat % 8 = 0)
    (awayHead : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 head 24)
    (apart : DisjointRead (vec + 8#64) 8 head 24)
    (begin_ : readLE m head 8 = a) (stop : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨coreRV64PopStackBase, r, m⟩ (fun t =>
      Changes ((vec + 8#64, 8) :: spots sp helperPopSlots) m t.mem ∧
      readLE t.mem (vec + 8#64) 8 = head ∧ (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      if a = 0 then t.pc = back
      else t.pc = HeapService.delete.base ∧ t.regs 1 = back ∧ t.regs 10 = a ∧
        t.regs 11 = word c) := by
  have ex := (linked .pop).2
  replace linked := (linked .pop).1
  simp only [Code.base, Code.image] at linked ex
  rw [show coreRV64PopStackBase = coreRV64PopStackBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  have r8 := field_access read level 8#64 8 (by decide) (by decide)
  have r0 := first_access read level 8 (by decide) (by decide)
  have w8 := field_access write level 8#64 8 (by decide) (by decide)
  have s16 := field_access source levelHead 16#64 8 (by decide) (by decide)
  have s0 := first_access source levelHead 8 (by decide) (by decide)
  have v8 := away.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 8 := by
    simpa using away.field 0 8 (by decide)
  have h16 := awayHead.field 16 8 (by decide)
  have h0 : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 head 8 := by
    simpa using awayHead.field 0 8 (by decide)
  have x16 := apart.field 16 8 (by decide)
  have x0 : DisjointRead (vec + 8#64) 8 head 8 := by simpa using apart.field 0 8 (by decide)
  have over : DisjointRead vec 24 (sp - BitVec.ofNat 64 65776) 67520 :=
    (Apart.of_reads (r := (vec, 24)) away).symm.reads
  have differ : (out == head + 24#64) = false := by simpa using some
  have back1 : head + 24#64 + 18446744073709551592#64 = head := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have back2 : head + 24#64 + 18446744073709551608#64 = head + 16#64 := by
    rw [BitVec.add_assoc]
    rfl
  rv_steps 7 linked ex room' [top, popGuard, at_, first, last, link, seen.slot, seen.value,
    StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, StackReads.foreign v8,
    StackReads.foreign v0, StackReads.foreign h0, StackReads.foreign h16, differ, back1, back2,
    begin_, stop, x0.read_store, x16.read_store, guardVec.read_store]
  have built {x y z w v : Word} : Changes ((vec + 8#64, 8) :: spots sp helperPopSlots) m
      (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 18446744073709551608#64) x)
        (sp + 18446744073709551600#64) y) (sp + 18446744073709551592#64) z)
        (sp + 18446744073709551576#64) w) (vec + 8#64) v) := by
    refine Changes.trans (.behind ?_) (.wider storeLE_changes)
    exact X86.StackReads.spot (X86.StackReads.spot (X86.StackReads.spot (X86.StackReads.spot .refl _
      (by decide)) _ (by decide)) _ (by decide)) _ (by decide)
  by_cases none : a = 0
  · rv_norm [none, beq_self_eq_true]
    rv_steps 2 linked ex room' [none, top, StackReads.beyond over, seen.value,
      StackReads.foreign seen.gap, guardVec.read_store, beq_self_eq_true, bne]
    refine ⟨_, .refl, built, X86.StackReads.eight _ _ _, ?_, even_link even⟩
    simp [saved, put_apply, top]
  · have some : (a == 0#64) = false := by simpa using none
    rv_norm [some]
    rv_steps 2 linked ex room' [some, top, StackReads.beyond over, seen.value,
      StackReads.foreign seen.gap, guardVec.read_store, beq_self_eq_true, bne, back2, stop,
      x16.read_store, StackReads.foreign h16, X86.Counts.distance]
    refine ⟨_, .refl, built, X86.StackReads.eight _ _ _, ?_, ?_⟩
    · simp [saved, put_apply, top]
    · simp only [show ¬a = 0#64 from none, ↓reduceIte]
      exact ⟨by dsimp only [HeapService.base]; decide, by simp [put_apply], by simp [put_apply],
        by simp [put_apply]⟩

/-- The top element is removed by a call. -/
theorem Stage.popCallWith (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) temp)
    (pc : u.pc = coreRV64PopStackBase) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (at_ : u.regs 10 = E.vec) (hold : EvalHold E u.regs) (regs : Regs vals u.regs)
    (held : ∀ v ∈ vals, v.1 ∈ saved) (small : ∀ b ∈ temp, b.2 < 2 ^ 64)
    (next : ∀ v, v.pc = back → EvalHold E v.regs → Regs vals v.regs →
      Untouched E helperPopSlots temp u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows temp →
      Served p lib post v) : Served p lib post u := by
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec : Span p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside fixed.ses.gap
  obtain ⟨header, end_, few, source, away, short⟩ := h.top fixed
  have seen := fixed.frame.seen fixed.ses h.work
  have same {f : Nat → Word} (kept : ∀ j ∈ 2 :: saved, f j = u.regs j) :
      EvalHold E f ∧ Regs vals f :=
    ⟨hold.keep fun j mem => kept j ((by decide : ∀ j ∈ evalKept, j ∈ 2 :: saved) j mem),
      fun v mem => (kept v.1 (List.mem_cons_of_mem _ (held v mem))).trans (regs v mem)⟩
  refine h.popped (os := helperPopSlots) (Q := fun t => t.pc = back) fixed even held small
    (by decide)
    (by decide) ?_ (fun t pc holdT regsT quiet stage => next t pc holdT regsT quiet stage) next
  have guardVec : DisjointRead (E.vec + 8#64) 8 cell 8 :=
    (fixed.ses.away.mono ((vecEnd E).trans fixed.inside)).reads
  have some : out ≠ nextPlace out rows + 24#64 := by
    have total : nextPlace out rows + 24#64 = out + word (24 * rows.length + 24) := by
      rw [nextPlace, BitVec.add_assoc]
      exact congrArg (out + ·) (X86.Counts.add _ 24)
    have differ := X86.Counts.differ out (n := 24 * rows.length + 24) (by omega) (by omega)
    rw [total]
    exact fun eq => by simp [← eq] at differ
  obtain ⟨pc0, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, keep, top, kept, rest⟩ := popBody (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) seen hold.all.1 at_ link even readVec writeVec fixed.vecEven
    fixed.apart.reads guardVec h.stack.first end_ some source (place_even h.even rows) away.reads
    ((h.topVec fixed).mono (vecEnd E)).reads header.first header.stop
  exact ⟨t, path, keep, top, (same kept).1, (same kept).2, rest⟩

end BtcLean.Impl.ISA.RV64.CoreEval
