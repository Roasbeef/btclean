import BtcLean.Impl.ISA.X86.InterpreterHashCode
import BtcLean.Impl.ISA.X86.InterpreterMultiCopyLoop

/-!
  # The private script code of CHECKMULTISIG on x86-64

  The code from +15983 to +16206 copies the script from the last code
  separator to the end into its own object at +1024. A copy of more than 28
  bytes needs a block.

  Checked claims:
  * The steps before the request, after it, and of the copy itself.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out dst data last : Word} {r : Nat → Word}
  {f : Flags} {n : Nat}

/-- The size field is written, and the bytes are copied. -/
theorem copyTail (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (dataAt : readLE m (sp + 88#64) 8 = data)
    (stopAt : readLE m (sp + 144#64) 8 = data + word n) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (readVec : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last)
    (apartVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24)
    (r6 : r 6 = dst) (r1 : r 1 = out) (r8 : r 8 = last) (small : n < 2 ^ 31)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable dst n)
    (apart : DisjointRead dst n data n) (away : DisjointRead dst n (sp + 160#64) 8)
    (away' : DisjointRead dst n vec 24) :
    CheckedArrives p ⟨evalEntry + 16125, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16206 ∧ t.fsBase = fs ∧ (∀ j ∈ [4, 5, 9, 12, 13, 14, 15],
        t.regs j = r j) ∧ t.regs 1 = out ∧ t.regs 8 = last ∧
      ByteCopy (storeLE 4 m (sp + 1052#64) (r 0)) t.mem dst data n n) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16125 = Part.body.base + 281 by decide]
  have r8' : UserSpan p.readable (vec + 8#64) 8 := readVec.field 8 8 (by decide)
  have r0' : UserSpan p.readable vec 8 := by simpa using readVec.field 0 8 (by decide)
  have v8 := apartVec.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
    simpa using apartVec.field 0 8 (by decide)
  x86_steps 2 linked ex room [frame, dataAt, stopAt, Counts.distance] 332
  generalize hm : storeLE 4 m (sp + 1052#64) (r 0) = m1 at linked ⊢
  have keep : Changes (spots sp [(1052, 4)]) m m1 := by
    rw [← hm]; spot_changes
  have full := full.changes keep (room.spots (by decide))
  have inner : Changes [(sp - BitVec.ofNat 64 65760, 67616)] m m1 :=
    keep.parts fun q mem => ⟨_, List.mem_singleton.mpr rfl, (by
      obtain rfl := List.mem_singleton.mp mem
      have := Part.at_ (s := (sp - BitVec.ofNat 64 65760, 67616)) (1052#64 + 65760#64) 4
        (show (1052#64 + 65760#64).toNat + 4 ≤ 67616 by decide)
      rwa [show sp - BitVec.ofNat 64 65760 + (1052#64 + 65760#64) = sp + 1052#64 by
        rw [BitVec.add_comm 1052#64, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this)⟩
  have f1 : readLE m1 vec 8 = out := (inner.read (.single v0)).trans first
  have l1 : readLE m1 (vec + 8#64) 8 = last := (inner.read (.single v8)).trans end_
  have c1 : readLE m1 (sp + 88#64) 8 = data :=
    (keep.read (StackBlock.clearSpot sp _ _ (by decide))).trans dataAt
  have s1 : readLE m1 (sp + 160#64) 8 = vec :=
    (keep.read (StackBlock.clearSpot sp _ _ (by decide))).trans vecAt
  clear hm keep inner
  have zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · have same : (data == data + word 0) = true := by simp [word]
    simp only [same, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j mem => ?_,
      by simp [put_apply, r1], by simp [put_apply, r8], .refl, fun _ lt => absurd lt (by omega)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put_apply]
  · have differ : (data == data + word n) = false := by
      rw [Bool.beq_comm]
      exact Counts.differ data pos (by omega)
    simp only [differ, Bool.false_eq_true, ↓reduceIte, zero]
    x86_steps 1 linked ex room [frame, c1, s1] 332
    refine seqPath (copyLoop full (data := data) (slot := dst) (n := n) (by simp [put_apply])
      (by simp [put_apply, r6]) (by simp [put_apply]) (by simp [put_apply]) pos (by omega)
      read write apart) (by decide) ?_
    clear linked ex
    rintro ⟨pc, r', f', m2, fs'⟩ ⟨rfl, rfl, copied, kept⟩
    dsimp only at copied kept
    have ex := (linked_part full .body).2
    have linked := (linked_part (full.changes copied.changes
      (List.forall_mem_singleton.mpr write)) .body).1
    simp only [Part.image] at linked ex
    have k3 : r' 3 = vec := (kept 3 (by simp)).trans (by simp [put_apply])
    have k5 : r' 5 = sp + 1840#64 := (kept 5 (by simp)).trans (by simp [put_apply, frame])
    have f2 : readLE m2 vec 8 = out := (copied.changes.read (.single
      (by simpa using away'.field 0 8 (by decide)))).trans f1
    have l2 : readLE m2 (vec + 8#64) 8 = last := (copied.changes.read (.single
      (away'.field 8 8 (by decide)))).trans l1
    have s2 : readLE m2 (sp + 160#64) 8 = vec := (copied.changes.read (.single away)).trans s1
    rw [show evalEntry + 16192 = Part.body.base + 348 by decide]
    x86_steps 1 linked ex room [k3, k5, f2, l2]
    rw [same_store s2]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, fun j mem => ?_,
      by simp [put_apply], by simp [put_apply], copied⟩
    have old := kept j (by
      intro bad
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem bad
      rcases bad with rfl | rfl <;> simp at mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [put_apply] using old

/-- A script code of up to 28 bytes is copied into the object. -/
theorem copyInline (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (dataAt : readLE m (sp + 88#64) 8 = data)
    (stopAt : readLE m (sp + 144#64) 8 = data + word n) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (readVec : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last)
    (apartVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24)
    (r1 : r 1 = out) (r8 : r 8 = last) (small : n ≤ 28)
    (read : UserSpan p.readable data n)
    (apart : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 data n) :
    CheckedArrives p ⟨evalEntry + 15983, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16206 ∧ t.fsBase = fs ∧ (∀ j ∈ [4, 5, 9, 12, 13, 14, 15],
        t.regs j = r j) ∧ t.regs 1 = out ∧ t.regs 8 = last ∧
      Changes (spots sp [(1024, 32)]) m t.mem ∧ readLE t.mem (sp + 1052#64) 4 = word n ∧
      ShaReply.argument t.mem (sp + 1024#64) (word n) = ShaReply.argument m data (word n)) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  have low := Counts.low (n := n) (by omega)
  have value' := Counts.value (n := n) (by omega)
  have direct := Counts.inline (n := n) (by omega)
  rw [show evalEntry + 15983 = Part.body.base + 139 by decide]
  x86_steps 5 linked ex room [frame, dataAt, stopAt, Counts.distance, low, value', direct,
    small, Counts.low28, decide_true, ↓reduceIte]
  generalize hm : storeLE 8 _ (sp + 1044#64) 0#64 = m1
  have keep : Changes (spots sp [(1024, 32)]) m m1 := by
    rw [← hm]; spot_changes
  clear hm linked
  have full := full.changes keep (room.spots (by decide))
  have inner : Changes [(sp - BitVec.ofNat 64 65760, 67616)] m m1 :=
    keep.parts (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton.mpr rfl, (by
      have := Part.at_ (s := (sp - BitVec.ofNat 64 65760, 67616)) (1024#64 + 65760#64) 32
        (show (1024#64 + 65760#64).toNat + 32 ≤ 67616 by decide)
      rwa [show sp - BitVec.ofNat 64 65760 + (1024#64 + 65760#64) = sp + 1024#64 by
        rw [BitVec.add_comm 1024#64, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this)⟩)
  have v8 := apartVec.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
    simpa using apartVec.field 0 8 (by decide)
  have cell (o : Word) (w : Word) (at_ : readLE m (sp + o) 8 = w)
      (gap : ∀ q ∈ [((1024 : Word), 32)], ∀ i : Fin 8, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
      readLE m1 (sp + o) 8 = w := (keep.read (StackBlock.clearSpot sp _ _ gap)).trans at_
  have outer (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616) {b : Word} {j : Nat}
      (clear : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 b j) :
      DisjointRead (sp + o) i b j := by
    have := clear.storeField (o + 65760#64).toNat i fit
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show sp - BitVec.ofNat 64 65760 + (o + 65760#64) = sp + o by
      rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  have window (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616) {b : Word} {j : Nat}
      (clear : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 b j) (le : n ≤ i := by omega) :
      DisjointRead (sp + o) n b j := outer o n (by omega) clear
  have own : UserSpan p.writable (sp + 1024#64) n := by
    simpa using (room.store 1024#64 32 (by decide)).field 0 n (by omega)
  refine joinPath (copyTail full room (r := _) (dst := sp + 1024#64) (data := data) (n := n)
    (vec := vec) (out := out) (last := last) (by simp [put_apply, frame])
    (cell _ _ dataAt (by decide)) (cell _ _ stopAt (by decide)) (cell _ _ vecAt (by decide)) readVec
    ((inner.read (.single v0)).trans first) ((inner.read (.single v8)).trans end_) apartVec
    (by simp [put_apply]) (by simp [put_apply, r1]) (by simp [put_apply, r8])
    (by omega) read own (window 1024#64 32 (by decide) apart)
    (DisjointRead.atOffsets sp fun i => ?_) (window 1024#64 32 (by decide) apartVec))
    (by decide) ?_
  · have : (160#64 + BitVec.ofNat 64 i.val - 1024#64).toNat ≥ 32 := by
      revert i; decide
    omega
  rintro t ⟨pc, tls, kept, one, eight, copied⟩
  have value : put (put (put (put (put (put (put r 0 data) (16 + 2 * 0) 0#64) (17 + 2 * 0) 0#64) 3
      (data + word n)) 3 (word n)) 0 (word n)) 6 (sp + 1024#64) 0 = word n := by simp [put_apply]
  rw [value] at copied
  have store : Changes (spots sp [(1024, 32)]) m (storeLE 4 m1 (sp + 1052#64) (word n)) :=
    keep.trans (by spot_changes)
  have bytes : Changes (spots sp [(1024, 28)]) (storeLE 4 m1 (sp + 1052#64) (word n)) t.mem :=
    copied.changes.parts (List.forall_mem_singleton.mpr
      ⟨(sp + 1024#64, 28), List.mem_singleton.mpr rfl, .head small⟩)
  refine ⟨pc, tls, fun j mem => (kept j mem).trans ?_, one, eight,
    store.trans (StackBlock.spots_cover bytes (by decide)), ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put_apply]
  · rw [bytes.read (StackBlock.clearSpot sp _ _ (by decide)), StackReads.four]
    exact low
  · rw [copied.argument (by omega)]
    refine store.argument ?_
    rw [value']
    exact .single (outer 1024#64 32 (by decide) apart)

/-- A longer script code needs a block of its length. -/
theorem copyRequest (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (dataAt : readLE m (sp + 88#64) 8 = data)
    (stopAt : readLE m (sp + 144#64) 8 = data + word n)
    (large : 28 < n) (small : n < 2 ^ 31) :
    CheckedArrives p ⟨evalEntry + 15983, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (put r 3 (word n)) heap (HeapService.malloc).base (evalEntry + 16067) t ∧
      t.regs 7 = word n ∧ Changes (spots sp [(8, 16), (32, 8), (1024, 32)]) m heap ∧
      readLE heap (sp + 8#64) 8 = r 1 ∧ readLE heap (sp + 16#64) 8 = r 8 ∧
      readLE heap (sp + 32#64) 8 = r 9) := by
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  have low := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n) (by omega)
  have direct := Counts.inline (n := n) (by omega)
  rw [show evalEntry + 15983 = Part.body.base + 139 by decide]
  x86_steps 8 linked ex room [top, frame, dataAt, stopAt, Counts.distance, low, value, direct,
    Nat.not_le.mpr large, Counts.low28, decide_false, ↓reduceIte, Bool.false_eq_true]
  refine ⟨by dsimp only; decide, _, .refl, _,
    ⟨?_, rfl, by rw [linkSlot_eq, show evalEntry + 16067#64 = Part.body.base + 223#64 by decide], ?_,
    ?_⟩, ?_, ?_, ?_,
    ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]
  · simp [put_apply]
  · spot_changes
  all_goals x86_norm [low]

/-- After the call the object gets its block, and the bytes are copied. -/
theorem copyResume {a nine : Word} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (dataAt : readLE m (sp + 88#64) 8 = data)
    (stopAt : readLE m (sp + 144#64) 8 = data + word n) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (readVec : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last)
    (apartVec : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24)
    (s8 : readLE m (sp + 8#64) 8 = out) (s16 : readLE m (sp + 16#64) 8 = last)
    (s32 : readLE m (sp + 32#64) 8 = nine) (block : r 0 = a) (length : r 3 = word n)
    (nonzero : a ≠ 0) (large : 28 < n) (small : n < 2 ^ 31)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable a n)
    (apart : DisjointRead a n data n)
    (away : DisjointRead a n (sp - BitVec.ofNat 64 65760) 67616) (awayVec : DisjointRead a n vec 24) :
    CheckedArrives p ⟨evalEntry + 16067, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16206 ∧ t.fsBase = fs ∧ (∀ j ∈ [4, 5, 12, 13, 14, 15],
        t.regs j = r j) ∧ t.regs 9 = nine ∧ t.regs 1 = out ∧ t.regs 8 = last ∧ ∃ heap,
      Changes (spots sp [(1024, 32)]) m heap ∧ readLE heap (sp + 1052#64) 4 = word (n + 29) ∧
      readLE heap (sp + 1024#64) 8 = a ∧ readLE heap (sp + 1032#64) 4 = word n ∧
      ByteCopy heap t.mem a data n n) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  have low := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n) (by omega)
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  have bound : (!decide (n < (BitVec.zeroExtend 64
      (BitVec.truncate 32 18446744073709551587#64)).toNat)) = false := by
    have : (BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551587#64)).toNat =
      4294967267 := by decide
    rw [this]
    simp
    omega
  have more : word n + 29#64 = word (n + 29) := Counts.add n 29
  have low' := Counts.low (n := n + 29) (by omega)
  rw [show evalEntry + 16067 = Part.body.base + 223 by decide]
  x86_steps 4 linked ex room [frame, dataAt, stopAt, s8, s16, s32, block, length, low, value, live,
    bound, more, low', ↓reduceIte, Bool.false_eq_true]
  generalize hm : storeLE 4 _ (sp + 1032#64) (word n) = m1
  have keep : Changes (spots sp [(1024, 32)]) m m1 := by
    rw [← hm]; spot_changes
  have b1 : readLE m1 (sp + 1024#64) 8 = a := by rw [← hm]; x86_norm [low]
  have l1 : readLE m1 (sp + 1032#64) 4 = word n := by rw [← hm]; x86_norm [low]
  clear hm linked
  have full := full.changes keep (room.spots (by decide))
  have inner : Changes [(sp - BitVec.ofNat 64 65760, 67616)] m m1 :=
    keep.parts (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton.mpr rfl, (by
      have := Part.at_ (s := (sp - BitVec.ofNat 64 65760, 67616)) (1024#64 + 65760#64) 32
        (show (1024#64 + 65760#64).toNat + 32 ≤ 67616 by decide)
      rwa [show sp - BitVec.ofNat 64 65760 + (1024#64 + 65760#64) = sp + 1024#64 by
        rw [BitVec.add_comm 1024#64, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this)⟩)
  have v8 := apartVec.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
    simpa using apartVec.field 0 8 (by decide)
  have cell (o : Word) (w : Word) (at_ : readLE m (sp + o) 8 = w)
      (gap : ∀ q ∈ [((1024 : Word), 32)], ∀ i : Fin 8, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
      readLE m1 (sp + o) 8 = w := (keep.read (StackBlock.clearSpot sp _ _ gap)).trans at_
  have slot (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616) :
      DisjointRead a n (sp + o) i := by
    have := away.field (o + 65760#64).toNat i fit
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show sp - BitVec.ofNat 64 65760 + (o + 65760#64) = sp + o by
      rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  refine joinPath (copyTail full room (r := _) (dst := a) (data := data) (n := n)
    (vec := vec) (out := out) (last := last) (by simp [put_apply, frame])
    (cell _ _ dataAt (by decide)) (cell _ _ stopAt (by decide)) (cell _ _ vecAt (by decide)) readVec
    ((inner.read (.single v0)).trans first) ((inner.read (.single v8)).trans end_) apartVec
    (by simp [put_apply]) (by simp [put_apply]) (by simp [put_apply])
    (by omega) read write apart (slot _ _ (by decide)) awayVec) (by decide) ?_
  rintro t ⟨pc, tls, kept, one, eight, copied⟩
  have value0 : put (put (put (put (put r 9 nine) 8 last) 1 out) 6 a) 0 (word (n + 29)) 0 =
      word (n + 29) := by simp [put_apply]
  rw [value0] at copied
  refine ⟨pc, tls, fun j mem => ?_, (kept 9 (by simp)).trans (by simp [put_apply]), one, eight, _,
    keep.trans ?_, ?_, ?_, ?_, copied⟩
  · refine (kept j (by revert mem; simp; omega)).trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put_apply]
  · spot_changes
  · rw [StackReads.four]
    exact low'
  · x86_norm [b1]
  · x86_norm [l1]

end BtcLean.Impl.ISA.X86.Interpreter.Multi
