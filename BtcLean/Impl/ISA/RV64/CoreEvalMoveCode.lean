import BtcLean.Impl.ISA.RV64.CoreEvalNumberCode

/-!
  # Moving a byte vector onto the script stack on RV64

  Handlers build a new element in a slot of the frame. This function gives
  the block of that vector to the script stack: it copies the three pointers
  behind the last header and clears the old ones.

  Checked claims:
  * The prologue saves the registers and tests if the outer block is full.
  * With room, one header is written and the end of the stack moves.
  * The epilogue restores the registers and returns.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp vec place stop src a b c back guard cell : Word}
  {r g : Nat → Word}

/-- The slots that the prologue writes. -/
def moverSlots : List (Word × Nat) :=
  [(18446744073709551528#64, 8), (18446744073709551544#64, 72)]

/-- The words that the epilogue reads. -/
def moverSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551528#64, guard), (18446744073709551544#64, g 24),
    (18446744073709551552#64, g 23), (18446744073709551560#64, g 22),
    (18446744073709551568#64, g 21), (18446744073709551576#64, g 20),
    (18446744073709551584#64, g 19), (18446744073709551592#64, g 18),
    (18446744073709551600#64, g 8), (18446744073709551608#64, back)]

/-- The registers that the epilogue needs, from the prologue on. -/
def moverLive (g : Nat → Word) (sp vec cell : Word) : List (Nat × Word) :=
  [(2, sp + 18446744073709551504#64), (3, g 3), (4, g 4), (9, g 9), (18, vec), (19, cell),
    (25, g 25), (26, g 26), (27, g 27)]

/-- These registers one by one. -/
theorem mover_all (h : Regs (moverLive g sp vec cell) r) :
    r 2 = sp + 18446744073709551504#64 ∧ r 3 = g 3 ∧ r 4 = g 4 ∧ r 9 = g 9 ∧ r 18 = vec ∧
    r 19 = cell ∧ r 25 = g 25 ∧ r 26 = g 26 ∧ r 27 = g 27 := by
  simpa [Regs, moverLive] using h

/-- A call returns with them. -/
theorem mover_back {q : Nat → Word} (h : Regs (moverLive g sp vec cell) q)
    (top : r 2 = sp + 18446744073709551504#64) (kept : ∀ j ∈ saved, r j = q j) :
    Regs (moverLive g sp vec cell) r := by
  have all := mover_all h
  have kept := saved_all.mp kept
  simp [Regs, moverLive, top, kept, all]

/-- The table entry of the stack guard, relative to the function. -/
private theorem moverGuard : coreRV64StackMoveBase + 7065418#64 = guardSlot := by decide

/-- The prologue. -/
theorem moverEnter (linked : MoveLinked p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard) (top : r 2 = sp)
    (link : r 1 = back) (at_ : r 10 = vec) (from_ : r 11 = src)
    (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (last : readLE m (vec + 8#64) 8 = place) (cap : readLE m (vec + 16#64) 8 = stop)
    (away : Apart (sp - BitVec.ofNat 64 65776, 67520) (vec, 24)) :
    CheckedArrives p ⟨coreRV64StackMoveBase, r, m⟩ (fun t =>
      t.pc = coreRV64StackMoveBase + (if place = stop then 112 else 48) ∧
      Regs (moverLive r sp vec cell) t.regs ∧ t.regs 8 = place ∧ t.regs 10 = vec ∧
      t.regs 11 = src ∧ t.regs 16 = stop ∧ Changes (spots sp moverSlots) m t.mem ∧
      Slots t.mem sp (moverSaved r guard back)) := by
  obtain ⟨linked, ex⟩ := linked
  rw [show coreRV64StackMoveBase = coreRV64StackMoveBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r16 := field_access read even 16#64 8 (by decide) (by decide)
  have low : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24 := away.reads
  have v8 := low.field 8 8 (by decide)
  have v16 := low.field 16 8 (by decide)
  by_cases same : place = stop
  · have equal : (place == stop) = true := by simpa using same
    rw [ite_eq_left same]
    rv_steps 11 linked ex room' [top, moverGuard, at_, from_, link, seen.slot, seen.value, last,
      cap, equal, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      StackReads.foreign v8, StackReads.foreign v16] 112
    refine ⟨_, .refl, rfl, ?_, rfl, at_, from_, rfl, by rv_spots, ?_⟩
    · simp [Regs, moverLive, put_apply]
    · simp only [Slots, moverSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> rv_norm [link]
  · have differ : (place == stop) = false := by simpa using same
    rw [ite_eq_right same]
    rv_steps 11 linked ex room' [top, moverGuard, at_, from_, link, seen.slot, seen.value, last,
      cap, differ, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      StackReads.foreign v8, StackReads.foreign v16] 48
    refine ⟨_, .refl, rfl, ?_, rfl, at_, from_, rfl, by rv_spots, ?_⟩
    · simp [Regs, moverLive, put_apply]
    · simp only [Slots, moverSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> rv_norm [link]

/-- The epilogue. -/
theorem moverLeave (linked : MoveLinked p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (live : Regs (moverLive g sp vec cell) r) (even : back.toNat % 2 = 0)
    (saves : Slots m sp (moverSaved g guard back)) (top : g 2 = sp) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 76, r, m⟩ (fun t => t.pc = back ∧
      (∀ j ∈ 2 :: saved, t.regs j = g j) ∧ t.mem = m) := by
  obtain ⟨linked, ex⟩ := linked
  simp only [Slots, moverSaved, List.forall_mem_cons] at saves
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := saves
  obtain ⟨r2, r3, r4, r9, r18, r19, r25, r26, r27⟩ := mover_all live
  have g2 := seen.read
  rv_steps 2 linked ex room' [r2, r19, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, seen.value, bne,
    beq_self_eq_true]
  refine ⟨_, .refl, even_link even, ?_, rfl⟩
  simp [saved, put_apply, *]

/-- One more store to a listed object. -/
theorem changes_field {rs : List (Word × Nat)} {heap : Memory} {x v : Word} {n k : Nat}
    (h : Changes rs m heap) (mem : (x, n) ∈ rs) (o : Word) (fit : o.toNat + k ≤ n) :
    Changes rs m (storeLE k heap (x + o) v) :=
  h.trans (.store mem fit (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) _ _)

/-- One more store to its first field. -/
theorem changes_first {rs : List (Word × Nat)} {heap : Memory} {x v : Word} {n k : Nat}
    (h : Changes rs m heap) (mem : (x, n) ∈ rs) (fit : k ≤ n) :
    Changes rs m (storeLE k heap x v) :=
  h.trans (.store (off := 0) mem (by omega) (by simp) _ _)

/-- Reads of one header after a store to another one, with and without
offsets. -/
theorem header_past {x y : Word} (away : Apart (x, 24) (y, 24)) :
    (∀ (o q v : Word) (h : Memory), o.toNat + 8 ≤ 24 → q.toNat + 8 ≤ 24 →
      readLE (storeLE 8 h (x + o) v) (y + q) 8 = readLE h (y + q) 8) ∧
    (∀ (q v : Word) (h : Memory), q.toNat + 8 ≤ 24 →
      readLE (storeLE 8 h x v) (y + q) 8 = readLE h (y + q) 8) ∧
    (∀ (o v : Word) (h : Memory), o.toNat + 8 ≤ 24 →
      readLE (storeLE 8 h (x + o) v) y 8 = readLE h y 8) ∧
    ∀ (v : Word) (h : Memory), readLE (storeLE 8 h x v) y 8 = readLE h y 8 := by
  have all (o q v : Word) (h : Memory) (fit : o.toNat + 8 ≤ 24) (fit' : q.toNat + 8 ≤ 24) :
      readLE (storeLE 8 h (x + o) v) (y + q) 8 = readLE h (y + q) 8 := by
    have gap := (away.reads.storeField o.toNat 8 fit).field q.toNat 8 fit'
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
    exact gap.read_store _ _
  refine ⟨all, fun q v h fit => ?_, fun o v h fit => ?_, fun v h => ?_⟩
  · simpa using all 0 q v h (by decide) fit
  · simpa using all o 0 v h fit (by decide)
  · simpa using all 0 0 v h (by decide) (by decide)

/-- The header moves and the source is cleared. -/
theorem moverStore (linked : MoveLinked p m) (at_ : r 8 = place) (from_ : r 11 = src)
    (vecAt : r 10 = vec) (live : Regs (moverLive g sp vec cell) r)
    (writeVec : Span p.writable vec 24) (write : Span p.writable place 24)
    (source : Span p.readable src 24) (clear : Span p.writable src 24)
    (evenV : vec.toNat % 8 = 0) (evenP : place.toNat % 8 = 0) (evenS : src.toNat % 8 = 0)
    (apart : Apart (place, 24) (vec, 24)) (apartS : Apart (place, 24) (src, 24))
    (apartV : Apart (src, 24) (vec, 24)) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = b) (stop : readLE m (src + 16#64) 8 = c) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 48, r, m⟩ (fun t =>
      t.pc = coreRV64StackMoveBase + 76 ∧ Regs (moverLive g sp vec cell) t.regs ∧
      Changes [(place, 24), (vec + 8#64, 8), (src, 24)] m t.mem ∧
      readLE t.mem place 8 = a ∧ readLE t.mem (place + 8#64) 8 = b ∧
      readLE t.mem (place + 16#64) 8 = c ∧ readLE t.mem (vec + 8#64) 8 = place + 24#64 ∧
      readLE t.mem src 8 = 0) := by
  obtain ⟨linked, ex⟩ := linked
  have v8 := field_access writeVec evenV 8#64 8 (by decide) (by decide)
  have w8 := field_access write evenP 8#64 8 (by decide) (by decide)
  have w16 := field_access write evenP 16#64 8 (by decide) (by decide)
  have w0 := first_access write evenP 8 (by decide) (by decide)
  have s8 := field_access source evenS 8#64 8 (by decide) (by decide)
  have s16 := field_access source evenS 16#64 8 (by decide) (by decide)
  have s0 := first_access source evenS 8 (by decide) (by decide)
  have c8 := field_access clear evenS 8#64 8 (by decide) (by decide)
  have c16 := field_access clear evenS 16#64 8 (by decide) (by decide)
  have c0 := first_access clear evenS 8 (by decide) (by decide)
  rv_steps 7 linked ex linked [at_, from_, vecAt, first, last, stop] 76
  have fromV := header_past apart.symm
  have fromS := header_past apartS.symm
  have over := header_past apartV.symm
  refine ⟨_, .refl, rfl, ?_, ?_, ?_, ?_, ?_, X86.StackReads.eight _ _ _, ?_⟩
  · have live := mover_all live
    simp [Regs, moverLive, put_apply, live]
  · have one : (place, 24) ∈ [(place, 24), (vec + 8#64, 8), (src, 24)] := by simp
    have three : (src, 24) ∈ [(place, 24), (vec + 8#64, 8), (src, 24)] := by simp
    have two : (vec + 8#64, 8) ∈ [(place, 24), (vec + 8#64, 8), (src, 24)] := by simp
    exact changes_first (changes_first (changes_field (changes_field (changes_first (changes_field
      (changes_field .refl one 8#64 (by decide)) one 16#64 (by decide)) one (by decide)) three
      16#64 (by decide)) three 8#64 (by decide)) three (by decide)) two (by decide)
  all_goals simp (disch := decide) only [fromV, fromS, over, X86.StackReads.skip,
    X86.StackReads.skipTop, X86.StackReads.eight]

end BtcLean.Impl.ISA.RV64.CoreEval
