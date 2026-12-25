import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalAppendStore
import BtcLean.Impl.ISA.RV64.CoreEvalHelpers
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The push of a short vector on RV64

  The function adds a copy of a vector to the script stack. The handlers
  use it for the two static answers, which have at most one byte. They call
  it when an element has just been removed, so that the outer block has
  room.

  Checked claims:
  * The machine steps before and after the request of a block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign StackReads.beyond StackReads.beyondTop Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {cell back guard vec sp place item ptr b stop : Word}
  {r g : Nat → Word} {len : Nat}

/-- The frame of the push function below the stack pointer of the handler. -/
def pushSlots : List (Word × Nat) :=
  [(18446744073709551512#64, 8), (18446744073709551528#64, 88)]

/-- The words that the epilogue reads. -/
def pushSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551512#64, guard), (18446744073709551528#64, g 25),
    (18446744073709551536#64, g 24), (18446744073709551544#64, g 23),
    (18446744073709551552#64, g 22), (18446744073709551560#64, g 21),
    (18446744073709551568#64, g 20), (18446744073709551576#64, g 19),
    (18446744073709551584#64, g 18), (18446744073709551592#64, g 9),
    (18446744073709551600#64, g 8), (18446744073709551608#64, back)]

/-- The registers of the function. -/
def pushLive (g : Nat → Word) (sp place vec cell item : Word) : List (Nat × Word) :=
  [(2, sp + 18446744073709551504#64), (3, g 3), (4, g 4), (8, place), (9, vec), (18, cell),
    (22, item), (26, g 26), (27, g 27)]

/-- The registers of the function one by one. -/
theorem pushLive_all (h : Regs (pushLive g sp place vec cell item) r) :
    r 2 = sp + 18446744073709551504#64 ∧ r 3 = g 3 ∧ r 4 = g 4 ∧ r 8 = place ∧ r 9 = vec ∧
    r 18 = cell ∧ r 22 = item ∧ r 26 = g 26 ∧ r 27 = g 27 := by
  simpa [Regs, pushLive] using h

/-- The table entry of the stack guard, relative to the function. -/
private theorem pushGuard : coreRV64StackPushBase + 7484032#64 = guardSlot := by decide

/-- The function saves the registers, clears the new header and asks for a
block. -/
theorem helperEnter (helpers : StackHelpers p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp) (at_ : r 10 = vec) (from_ : r 11 = item) (link : r 1 = back)
    (read : Span p.readable vec 24) (level : vec.toNat % 8 = 0)
    (away : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24)
    (last : readLE m (vec + 8#64) 8 = place) (end_ : readLE m (vec + 16#64) 8 = stop)
    (some : place ≠ stop) (write : Span p.writable place 24) (levelPlace : place.toNat % 8 = 0)
    (source : Span p.readable item 24) (levelItem : item.toNat % 8 = 0)
    (awayItem : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 item 24)
    (begin_ : readLE m item 8 = ptr) (sourceEnd : readLE m (item + 8#64) 8 = ptr + word len)
    (short : len ≤ 1) :
    CheckedArrives p ⟨coreRV64StackPushBase, r, m⟩ (fun t => ∃ heap,
      Changes (spots sp pushSlots) m heap ∧ Slots heap sp (pushSaved r guard back) ∧
      Changes [(place, 24)] heap t.mem ∧
      Regs (pushLive r sp place vec cell item) t.regs ∧
      if len = 0 then t.pc = coreRV64StackPushBase + 92 ∧ t.regs 15 = 0 ∧ t.regs 19 = 0
      else t.pc = HeapService.new.base ∧ t.regs 1 = coreRV64StackPushBase + 90 ∧
        t.regs 10 = word len ∧ t.regs 19 = word len) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreRV64StackPushBase = coreRV64StackPushBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  have r8 := field_access read level 8#64 8 (by decide) (by decide)
  have r16 := field_access read level 16#64 8 (by decide) (by decide)
  have w8 := field_access write levelPlace 8#64 8 (by decide) (by decide)
  have w16 := field_access write levelPlace 16#64 8 (by decide) (by decide)
  have w0 := first_access write levelPlace 8 (by decide) (by decide)
  have s8 := field_access source levelItem 8#64 8 (by decide) (by decide)
  have s0 := first_access source levelItem 8 (by decide) (by decide)
  have v8 := away.field 8 8 (by decide)
  have v16 := away.field 16 8 (by decide)
  have i8 := awayItem.field 8 8 (by decide)
  have i0 : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 item 8 := by
    simpa using awayItem.field 0 8 (by decide)
  have differ : (place == stop) = false := by simpa using some
  rv_steps 14 linked ex room' [top, pushGuard, at_, from_, last, end_, link, seen.slot, seen.value,
    StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, StackReads.foreign v8,
    StackReads.foreign v16, StackReads.foreign i8, StackReads.foreign i0, differ, begin_,
    sourceEnd, X86.Counts.distance]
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
  clear hm linked
  have linked := ((helpers.changes keep (room'.spots (by decide))) .push).1
  simp only [Helper.base, Helper.image] at linked
  replace linked := linked.afterStore 8 0#64 (writeApart w0.2 ex.2)
  have built : Changes [(place, 24)] heap (storeLE 8 (storeLE 8 (storeLE 8 heap place 0#64)
      (place + 8#64) 0#64) (place + 16#64) 0#64) := by rv_fields
  by_cases none : len = 0
  · subst none
    have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
    rv_steps 4 linked ex room' [zero, BitVec.sub_self, beq_self_eq_true] 92
    refine ⟨_, .refl, heap, keep, saves, built, ?_, rfl, rfl, rfl⟩
    simp [Regs, pushLive, put_apply]
  · have one : len = 1 := by omega
    subst one
    have some' : (ptr + word 1 == ptr) = false := X86.Counts.differ ptr (by decide) (by decide)
    have plus : ((word 1).toInt < (0#64 : Word).toInt) = False := by decide
    rv_steps 5 linked ex room' [some', X86.Counts.distance, plus]
    refine ⟨_, .refl, heap, keep, saves, built, ?_, by dsimp only [HeapService.base]; decide, rfl,
      rfl, rfl⟩
    simp [Regs, pushLive, put_apply]

/-- The new block goes to X15. -/
theorem helperTaken (helpers : StackHelpers p m) :
    CheckedArrives p ⟨coreRV64StackPushBase + 90, r, m⟩ (fun t =>
      t = ⟨coreRV64StackPushBase + 92, put r 15 (r 10), m⟩) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rv_steps 1 linked ex linked [helpers] 92
  exact ⟨_, .refl, rfl⟩

/-- The header gets the block and its end. The byte is copied, and the stack
ends one header later. -/
theorem helperStore (helpers : StackHelpers p m) (hold : Regs (pushLive g sp place vec cell item) r)
    (block : r 15 = b) (count : r 19 = word len) (short : len ≤ 1)
    (read : Span p.readable vec 24) (writeVec : Span p.writable vec 24)
    (level : vec.toNat % 8 = 0) (last : readLE m (vec + 8#64) 8 = place)
    (write : Span p.writable place 24) (levelPlace : place.toNat % 8 = 0)
    (source : Span p.readable item 24) (levelItem : item.toNat % 8 = 0)
    (begin_ : readLE m item 8 = ptr) (sourceEnd : readLE m (item + 8#64) 8 = ptr + word len)
    (placeVec : Apart (place, 24) (vec, 24)) (placeItem : Apart (place, 24) (item, 24))
    (byte : len = 1 → DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1 ∧
      Apart (b, 1) (vec, 24) ∧ Apart (b, 1) (place, 24) ∧ Apart (place, 24) (ptr, 1)) :
    CheckedArrives p ⟨coreRV64StackPushBase + 92, r, m⟩ (fun t =>
      Changes [(b, len), (place, 24), (vec + 8#64, 8)] m t.mem ∧ readLE t.mem place 8 = b ∧
      readLE t.mem (place + 8#64) 8 = b + word len ∧
      readLE t.mem (place + 16#64) 8 = b + word len ∧
      readLE t.mem (vec + 8#64) 8 = place + 24#64 ∧ (len = 1 → t.mem b = m ptr) ∧
      Regs (pushLive g sp place vec cell item) t.regs ∧ t.pc = coreRV64StackPushBase + 144) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r22, r26, r27⟩ := pushLive_all hold
  have v8 := field_access read level 8#64 8 (by decide) (by decide)
  have x8 := field_access writeVec level 8#64 8 (by decide) (by decide)
  have w8 := field_access write levelPlace 8#64 8 (by decide) (by decide)
  have w16 := field_access write levelPlace 16#64 8 (by decide) (by decide)
  have w0 := first_access write levelPlace 8 (by decide) (by decide)
  have s8 := field_access source levelItem 8#64 8 (by decide) (by decide)
  have s0 := first_access source levelItem 8 (by decide) (by decide)
  rv_steps 3 linked ex linked [r8, r9, r22, block, count]
  generalize hm : storeLE 8 _ (place + 16#64) _ = heap at linked ⊢
  have built : Changes [(place, 24)] m heap := by rw [← hm]; rv_fields
  have head0 : readLE heap place 8 = b := by rw [← hm]; rv_norm [r8]
  have head16 : readLE heap (place + 16#64) 8 = b + word len := by
    rw [← hm]
    exact (X86.StackReads.eight _ _ _).trans (BitVec.add_comm _ _)
  clear hm
  have outside {a : Word} {i : Nat} (gap : Apart (place, 24) (a, i)) :
      readLE heap a i = readLE m a i :=
    built.read (Clear.apart (r := (a, i)) (List.forall_mem_singleton.mpr gap))
  have field {a : Word} (gap : Apart (place, 24) (a, 24)) (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE heap (a + o) 8 = readLE m (a + o) 8 :=
    outside (gap.mono_right (Part.at_ (s := (a, 24)) o 8 fit))
  have item0 := field placeItem 0#64 (by decide)
  rw [BitVec.add_zero] at item0
  replace item0 := item0.trans begin_
  have item8 := (field placeItem 8#64 (by decide)).trans sourceEnd
  have last' := (field placeVec 8#64 (by decide)).trans last
  have fit8 : (8#64 : Word).toNat + 8 ≤ 24 := by decide
  have endPart : Part (vec + 8#64, 8) (vec, 24) := Part.at_ (s := (vec, 24)) 8#64 8 fit8
  have placePart : Part (place + 8#64, 8) (place, 24) := Part.at_ (s := (place, 24)) 8#64 8 fit8
  have gap8 : DisjointRead (vec + 8#64) 8 place 24 := (placeVec.mono_right endPart).symm.reads
  have gap0 : DisjointRead (vec + 8#64) 8 place 8 := fun i lt => gap8 i (by omega)
  have gap88 := gap8.field 8 8 (by decide)
  have gap816 := gap8.field 16 8 (by decide)
  have fromVec : DisjointRead (place + 8#64) 8 (vec + 8#64) 8 :=
    ((placeVec.mono placePart).mono_right endPart).reads
  have finish {h2 : Memory} (copy : Changes [(b, len)] heap h2) (h0 : readLE h2 place 8 = b)
      (h16 : readLE h2 (place + 16#64) 8 = b + word len) (same : len = 1 → h2 b = m ptr) :
      let q := storeLE 8 (storeLE 8 h2 (place + 8#64) (b + word len)) (vec + 8#64) (place + 24#64)
      Changes [(b, len), (place, 24), (vec + 8#64, 8)] m q ∧ readLE q place 8 = b ∧
        readLE q (place + 8#64) 8 = b + word len ∧ readLE q (place + 16#64) 8 = b + word len ∧
        readLE q (vec + 8#64) 8 = place + 24#64 ∧ (len = 1 → q b = m ptr) := by
    have tail : Changes [(place + 8#64, 8), (vec + 8#64, 8)] h2 (storeLE 8 (storeLE 8 h2
        (place + 8#64) (b + word len)) (vec + 8#64) (place + 24#64)) :=
      (storeLE_changes.wider).trans storeLE_changes.behind
    refine ⟨((built.wider.behind).trans copy.wider).trans (tail.parts ?_), ?_, ?_, ?_,
      X86.StackReads.eight _ _ _, fun one => ?_⟩
    · exact List.forall_mem_cons.mpr ⟨⟨(place, 24), by simp, placePart⟩,
        List.forall_mem_singleton.mpr ⟨(vec + 8#64, 8), by simp, .refl⟩⟩
    · rw [gap0.read_store]
      rv_norm [h0]
    · rw [gap88.read_store]
      exact X86.StackReads.eight _ _ _
    · rw [gap816.read_store]
      rv_norm [h16]
    · obtain ⟨-, -, b3, b4, -⟩ := byte one
      refine (tail b (outside_iff.mpr (List.forall_mem_cons.mpr
        ⟨fun hit => (b4.mono_right placePart) b (by simp [Hits]) hit, List.forall_mem_singleton.mpr
          fun hit => (b3.mono_right endPart) b (by simp [Hits]) hit⟩))).trans (same one)
  by_cases none : len = 0
  · subst none
    have zero : ptr + word 0 = ptr := BitVec.add_zero ptr
    have few : ((0#64 : Word).toInt ≤ (1#64 : Word).toInt) = True := by decide
    have zeroB : word 0 + b = b := BitVec.zero_add b
    have nil : word 0 = (0#64 : Word) := rfl
    rv_steps 4 linked ex linked [r8, r9, r22, block, count, item0, item8, zero, zeroB, nil, few,
      BitVec.sub_self, bne, last', fromVec.read_store] 144
    have done := finish (h2 := heap) .refl head0 head16 (by simp)
    rw [show b + word 0 = b from BitVec.add_zero b] at done
    obtain ⟨d1, d2, d3, d4, d5, -⟩ := done
    refine ⟨_, .refl, d1, d2, d3, d4, d5, by simp, ?_, rfl⟩
    simp [Regs, pushLive, put_apply, *]
  · obtain rfl : len = 1 := by omega
    obtain ⟨b1, b2, b3, b4, b5⟩ := byte rfl
    have few : ((1#64 : Word).toInt ≤ (1#64 : Word).toInt) = True := by decide
    have one : word 1 = (1#64 : Word) := rfl
    have dist := X86.Counts.distance ptr 1
    have keepB {a : Word} {n : Nat} (gap : Apart (b, 1) (a, n)) :
        readLE (storeLE 1 heap b (readLE heap ptr 1)) a n = readLE heap a n :=
      storeLE_changes.read (Clear.apart (r := (a, n)) (List.forall_mem_singleton.mpr gap))
    have fit16 : (16#64 : Word).toNat + 8 ≤ 24 := by decide
    have byteAt : heap ptr = m ptr := built ptr (outside_iff.mpr (List.forall_mem_singleton.mpr
      fun hit => b5 ptr hit (by simp [Hits])))
    have done := finish (h2 := storeLE 1 heap b (readLE heap ptr 1)) storeLE_changes
      ((keepB (b4.mono_right (.head (by decide)))).trans head0)
      ((keepB (b4.mono_right (Part.at_ (s := (place, 24)) 16#64 8 fit16))).trans head16)
      (fun _ => by simp [storeLE, readLE, byteAt])
    have lastB := (keepB (b3.mono_right endPart)).trans last'
    rv_steps 6 linked ex linked [r8, r9, r22, block, count, item0, item8, dist, few, bne, last',
      fromVec.read_store, lastB] 144
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := done
    refine ⟨_, .refl, d1, d2, d3, d4, d5, fun _ => d6 rfl, ?_, rfl⟩
    simp [Regs, pushLive, put_apply, *]

/-- The epilogue restores the registers. -/
theorem helperLeave (helpers : StackHelpers p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (hold : Regs (pushLive g sp place vec cell item) r) (even : back.toNat % 2 = 0)
    (saves : Slots m sp (pushSaved g guard back)) (top : g 2 = sp) :
    CheckedArrives p ⟨coreRV64StackPushBase + 144, r, m⟩ (fun t => t.pc = back ∧ t.mem = m ∧
      ∀ j ∈ 2 :: saved, t.regs j = g j) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  obtain ⟨r2, r3, r4, r8, r9, r18, r22, r26, r27⟩ := pushLive_all hold
  simp only [Slots, pushSaved, List.forall_mem_cons] at saves
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := saves
  have g2 := seen.read
  rv_steps 2 linked ex room' [r2, r18, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    seen.value, bne, beq_self_eq_true]
  refine ⟨_, .refl, even_link even, rfl, ?_⟩
  simp [saved, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval
