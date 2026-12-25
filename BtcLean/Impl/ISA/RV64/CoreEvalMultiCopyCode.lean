import BtcLean.Impl.ISA.RV64.CoreCalling
import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.RV64.CoreEvalMultiCopyLoop

/-!
  # The private script code of CHECKMULTISIG on RV64

  The code from +10482 to +10612 copies the script from the last code
  separator to the end into its own object at +896. A copy of more than 28
  bytes needs a block.

  Checked claims:
  * The steps before the request, after it, and of the copy itself.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp vec out dst data last : Word} {r : Nat → Word}
  {n : Nat}

/-- The registers that the copy keeps. -/
def copyKept : List Nat := 2 :: 16 :: saved

/-- The size field is written, and the bytes are copied. -/
theorem copyTail (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (dataAt : readLE m (sp + 48#64) 8 = data) (stopAt : r 27 = data + word n)
    (length : r 25 = word n) (vecAt : r 9 = vec) (readVec : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last)
    (apartVec : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24)
    (r15 : r 15 = dst) (r13 : r 13 = out) (r14 : r 14 = out) (r26 : r 26 = last)
    (small : n < 2 ^ 31) (read : Span p.readable data n) (write : Span p.writable dst n)
    (apart : DisjointRead dst n data n) (away : DisjointRead dst n vec 24) :
    CheckedArrives p ⟨evalEntry + 10572, r, m⟩ (fun t =>
      t.pc = evalEntry + 10612 ∧ (∀ j ∈ copyKept, t.regs j = r j) ∧ t.regs 13 = out ∧
      t.regs 14 = out ∧
      ByteCopy (storeLE 4 m (sp + 924#64) (r 12)) t.mem dst data n n) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 10572 = Part.body.base + 184 by decide]
  have r8 := field_access readVec even 8#64 8 (by decide) (by decide)
  have r0 := first_access readVec even 8 (by decide) (by decide)
  have v8 := apartVec.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 8 := by
    simpa using apartVec.field 0 8 (by decide)
  rv_steps 1 linked ex room [top, dataAt, stopAt, length, r15]
  generalize hm : storeLE 4 m (sp + 924#64) (r 12) = m1 at linked ⊢
  have keep : Changes (spots sp [(924#64, 4)]) m m1 := by
    rw [← hm]; slot_changes
  have full := full.changes keep (room.spots (by decide))
  have inner := inFrame keep (by decide)
  have f1 : readLE m1 vec 8 = out := (inner.read (.single v0)).trans first
  have l1 : readLE m1 (vec + 8#64) 8 = last := (inner.read (.single v8)).trans end_
  clear hm keep inner
  rv_steps 1 linked ex room [stopAt, length, r15]
  have value := X86.Counts.value (n := n) (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · have same : (data + word 0 == data) = true := by simp [word]
    simp only [same, ↓reduceIte]
    exact ⟨_, .refl, by dsimp only; decide, by simp [copyKept, saved, put_apply], r13, r14, .refl,
      fun _ lt => absurd lt (by omega)⟩
  · simp only [X86.Counts.differ data pos (by omega), Bool.false_eq_true, ↓reduceIte]
    refine seqPath (copyLoop full (data := data) (slot := dst) (n := n) (by simp [put_apply])
      (by simp [put_apply, r15]) (by simp [put_apply]) pos (by omega) read write apart)
      (by decide) ?_
    clear linked ex
    rintro ⟨pc, r', m2⟩ ⟨rfl, copied, kept⟩
    dsimp only at copied kept
    have ex := (linked_part full .body).2
    have linked := (linked_part (full.changes copied.changes
      (List.forall_mem_singleton.mpr write)) .body).1
    simp only [Part.image] at linked ex
    have k9 : r' 9 = vec := (kept 9 (by simp)).trans (by simp [put_apply, vecAt])
    have f2 : readLE m2 vec 8 = out := (copied.changes.read (.single
      (by simpa using away.field 0 8 (by decide)))).trans f1
    have l2 : readLE m2 (vec + 8#64) 8 = last := (copied.changes.read (.single
      (away.field 8 8 (by decide)))).trans l1
    rw [show evalEntry + 10604 = Part.body.base + 216 by decide]
    rv_steps 1 linked ex room [k9, f2, l2] 224
    refine ⟨_, .refl, by dsimp only; decide, fun j mem => ?_, by simp [put_apply],
      by simp [put_apply], copied⟩
    have old := kept j (by
      intro bad
      simp only [copyKept, saved, List.mem_cons, List.not_mem_nil, or_false] at mem bad
      omega)
    simp only [copyKept, saved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp_all [put_apply]

/-- A script code of up to 28 bytes is copied into the object. -/
theorem copyInline (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (dataAt : readLE m (sp + 48#64) 8 = data) (stopAt : r 27 = data + word n)
    (vecAt : r 9 = vec) (readVec : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last)
    (apartVec : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24)
    (r13 : r 13 = out) (r14 : r 14 = out) (r26 : r 26 = last)
    (small : n ≤ 28) (read : Span p.readable data n)
    (apart : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 data n) :
    CheckedArrives p ⟨evalEntry + 10482, r, m⟩ (fun t =>
      t.pc = evalEntry + 10612 ∧ (∀ j ∈ copyKept, j ≠ 25 → t.regs j = r j) ∧ t.regs 13 = out ∧
      t.regs 14 = out ∧
      Changes (spots sp [(896, 32)]) m t.mem ∧ readLE t.mem (sp + 924#64) 4 = word n ∧
      ShaReply.argument t.mem (sp + 896#64) (word n) = ShaReply.argument m data (word n)) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  have low := X86.Counts.signed (n := n) (by omega)
  have value := X86.Counts.value (n := n) (by omega)
  rw [show evalEntry + 10482 = Part.body.base + 94 by decide]
  rv_steps 6 linked ex room [top, dataAt, stopAt, X86.Counts.distance, low, value, small]
  generalize hm : storeLE 4 _ (sp + 924#64) 0#64 = m1
  have keep : Changes (spots sp [(896, 32)]) m m1 := by
    rw [← hm]; slot_changes
  clear hm linked
  have full := full.changes keep (room.spots (by decide))
  refine enterPart .inline 0 full (by decide) fun code exT => ?_
  simp only [Part.image] at code exT
  rv_steps 1 code exT room [top]
  have inner := inFrame keep (by decide)
  have v8 := apartVec.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 8 := by
    simpa using apartVec.field 0 8 (by decide)
  have dataAt' : readLE m1 (sp + 48#64) 8 = data :=
    (keep.read (StackBlock.clearSpot sp _ _ (by decide))).trans dataAt
  have window {b : Word} {j : Nat} (clear : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 b j) :
      DisjointRead (sp + 896#64) n b j :=
    slotApart clear _ _ (le_trans (Nat.add_le_add_left (small.trans (by decide : 28 ≤ 32)) _)
      (by decide))
  have own : Span p.writable (sp + 896#64) n := by
    simpa using (room.own 896#64 32 (by decide)).field 0 n (by omega)
  refine joinPath (copyTail full room (dst := sp + 896#64) (data := data) (n := n)
    (vec := vec) (out := out) (last := last) (by simp [put_apply, top]) dataAt'
    (by simp [put_apply, stopAt]) (by simp [put_apply]) (by simp [put_apply, vecAt]) readVec even
    ((inner.read (.single v0)).trans first) ((inner.read (.single v8)).trans end_) apartVec
    (by simp [put_apply]) (by simp [put_apply, r13]) (by simp [put_apply, r14])
    (by simp [put_apply, r26]) (by omega) read own (window apart) (window apartVec))
    (by decide) ?_
  rintro t ⟨pc, kept, one, two, copied⟩
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at copied
  have store : Changes (spots sp [(896, 32)]) m (storeLE 4 m1 (sp + 924#64) (word n)) :=
    keep.trans (by slot_changes)
  have bytes : Changes (spots sp [(896, 28)]) (storeLE 4 m1 (sp + 924#64) (word n)) t.mem :=
    copied.changes.parts (List.forall_mem_singleton.mpr
      ⟨(sp + 896#64, 28), List.mem_singleton.mpr rfl, .head small⟩)
  refine ⟨pc, fun j mem far => (kept j mem).trans ?_, one, two,
    store.trans (StackBlock.spots_cover bytes (by decide)), ?_, ?_⟩
  · have ne : j ≠ 15 ∧ j ≠ 12 ∧ j ≠ 11 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert mem <;> decide
    simp [put_apply, ne.1, ne.2.1, ne.2.2, far]
  · rw [bytes.read (StackBlock.clearSpot sp _ _ (by decide)), X86.StackReads.four]
    exact X86.Counts.low (by omega)
  · rw [copied.argument (by omega)]
    refine store.argument ?_
    rw [value]
    exact .single (slotApart apart _ _ (by decide))

/-- The slots that the request changes. -/
def askSlots : List (Word × Nat) := [(144, 16), (160, 8), (176, 8), (896, 32)]

/-- A longer script code needs a block of its length. -/
theorem copyRequest (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (dataAt : readLE m (sp + 48#64) 8 = data) (stopAt : r 27 = data + word n)
    (large : 28 < n) (small : n < 2 ^ 31) :
    CheckedArrives p ⟨evalEntry + 10482, r, m⟩ (fun t => ∃ heap,
      Calling sp (put r 25 (word n)) heap (HeapService.malloc).base (evalEntry + 10540) t ∧
      t.regs 10 = word n ∧ Changes (spots sp askSlots) m heap ∧
      readLE heap (sp + 144#64) 8 = word n ∧ readLE heap (sp + 152#64) 8 = r 16 ∧
      readLE heap (sp + 160#64) 8 = r 13 ∧ readLE heap (sp + 176#64) 8 = r 13) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  have low := X86.Counts.signed (n := n) (by omega)
  have value := X86.Counts.value (n := n) (by omega)
  rw [show evalEntry + 10482 = Part.body.base + 94 by decide]
  rv_steps 11 linked ex room [top, dataAt, stopAt, X86.Counts.distance, low, value,
    Nat.not_le.mpr large, shifts (n := n) (by omega)]
  refine ⟨_, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
    show Part.body.base + 152#64 = _ by decide, top, by simp [saved, put_apply]⟩, rfl,
    by unfold askSlots; slot_changes, ?_, ?_, ?_, ?_⟩ <;> rv_norm [top]

/-- After the call the object gets its block, and the bytes are copied. -/
theorem copyResume {a sigs : Word} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (dataAt : readLE m (sp + 48#64) 8 = data) (stopAt : r 27 = data + word n)
    (length : r 25 = word n) (vecAt : r 9 = vec) (readVec : Span p.readable vec 24)
    (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last)
    (apartVec : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24)
    (s144 : readLE m (sp + 144#64) 8 = word n) (s152 : readLE m (sp + 152#64) 8 = sigs)
    (s160 : readLE m (sp + 160#64) 8 = out) (s176 : readLE m (sp + 176#64) 8 = out)
    (r26 : r 26 = last) (block : r 10 = a) (nonzero : a ≠ 0) (large : 28 < n) (small : n < 2 ^ 30)
    (read : Span p.readable data n) (write : Span p.writable a n)
    (apart : DisjointRead a n data n) (awayVec : DisjointRead a n vec 24) :
    CheckedArrives p ⟨evalEntry + 10540, r, m⟩ (fun t =>
      t.pc = evalEntry + 10612 ∧ (∀ j ∈ copyKept, j ≠ 16 → t.regs j = r j) ∧ t.regs 16 = sigs ∧
      t.regs 13 = out ∧ t.regs 14 = out ∧ ∃ heap,
      Changes (spots sp [(896, 32)]) m heap ∧ readLE heap (sp + 924#64) 4 = word (n + 29) ∧
      readLE heap (sp + 896#64) 8 = a ∧ readLE heap (sp + 904#64) 4 = word n ∧
      ByteCopy heap t.mem a data n n) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  have value := X86.Counts.value (n := n + 29) (by omega)
  have more := addSigned (n := n) (k := 29) (by omega)
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  rw [show evalEntry + 10540 = Part.body.base + 152 by decide]
  rv_steps 4 linked ex room [top, s144, s152, s160, s176, block, live, bne, more, value,
    show ¬n + 29 ≤ 28 by omega]
  generalize hm : storeLE 8 (storeLE 4 m (sp + 904#64) (word n)) (sp + 896#64) a = m1
  have keep : Changes (spots sp [(896, 32)]) m m1 := by
    rw [← hm]; slot_changes
  have b1 : readLE m1 (sp + 896#64) 8 = a := by rw [← hm]; rv_norm [top]
  have low := X86.Counts.low (n := n) (by omega)
  have l1 : readLE m1 (sp + 904#64) 4 = word n := by rw [← hm]; rv_norm [low]
  clear hm linked
  have full := full.changes keep (room.spots (by decide))
  have inner := inFrame keep (by decide)
  have v8 := apartVec.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 8 := by
    simpa using apartVec.field 0 8 (by decide)
  have dataAt' : readLE m1 (sp + 48#64) 8 = data :=
    (keep.read (StackBlock.clearSpot sp _ _ (by decide))).trans dataAt
  refine joinPath (copyTail full room (dst := a) (data := data) (n := n)
    (vec := vec) (out := out) (last := last) (by simp [put_apply, top]) dataAt'
    (by simp [put_apply, stopAt]) (by simp [put_apply, length]) (by simp [put_apply, vecAt]) readVec
    even ((inner.read (.single v0)).trans first) ((inner.read (.single v8)).trans end_) apartVec
    (by simp [put_apply]) (by simp [put_apply]) (by simp [put_apply])
    (by simp [put_apply, r26]) (by omega) read write apart awayVec) (by decide) ?_
  rintro t ⟨pc, kept, one, two, copied⟩
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at copied
  refine ⟨pc, fun j mem far => (kept j mem).trans ?_, (kept 16 (by decide)).trans (by
    simp [put_apply]), one, two, _, keep.trans (by slot_changes), ?_, ?_, ?_, copied⟩
  · have ne : j ≠ 15 ∧ j ≠ 12 ∧ j ≠ 11 ∧ j ≠ 13 ∧ j ≠ 14 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert mem <;> decide
    simp [put_apply, ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2, far]
  · rw [X86.StackReads.four]
    exact X86.Counts.low (by omega)
  · rv_norm [b1]
  · rv_norm [l1]

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
