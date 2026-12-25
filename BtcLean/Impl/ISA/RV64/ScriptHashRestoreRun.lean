import BtcLean.Impl.ISA.GoFrameLift
import BtcLean.Impl.ISA.RV64.GrowList
import BtcLean.Impl.ISA.RV64.ScriptHashReplace
import BtcLean.Impl.ISA.RV64.ScriptHashRestored

/-!
  # Step turns to the redeem script on RV64

  After the parse check, Step appends the redeem script to the script list and
  restores the saved stack without its last item. This joins the blocks of
  Step with the calls to growslice and setStack.

  Checked claims:
  * Every run reaches the tokenizer setup with the redeem script's header.
  * The stack then holds the saved headers except the last one.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m heap : Memory} {r : Nat → Word} {vm main pair q data len cap g : Word}
  {n k : Nat}

/-- Every run extends the script list, restores the stack and loads the redeem
script. -/
theorem restoreRun (grow : GrowsList p lib H) (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 304 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (jump : Linked p I m (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (body : Linked p I m (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (set : Linked p I m (btcdRV64SetStackBase, btcdRV64SetStack))
    (drop : Linked p I m (btcdRV64DropNBase, btcdRV64DropN))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (desc : Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
      Span I btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
      Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType m)
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (top : r 2 = a.sp) (thread : r 27 = g) (nil : r 10 = 0)
    (saved : readLE m (a.sp + 264) 8 = vm)
    (redeem : readLE m (a.sp + 216) 8 = data ∧ readLE m (a.sp + 96) 8 = len ∧
      readLE m (a.sp + 112) 8 = cap)
    (index : readLE m (vm + 152) 8 = 2) (version : readLE m (vm + 80) 2 = 0)
    (list : readLE m (vm + 128) 8 = pair ∧ readLE m (vm + 136) 8 = 2 ∧ readLE m (vm + 144) 8 = 2)
    (array : Span I pair 48 ∧ Span p.readable pair 48)
    (stack : SliceAt m (vm + 288) main (word k) 1003) (some_ : 0 < k) (old : k ≤ 1000)
    (slice : readLE m (vm + 264) 8 = q ∧ readLE m (vm + 272) 8 = word (n + 1) ∧
      readLE m (vm + 280) 8 = word (n + 1)) (few : n ≤ 1000)
    (source : Span I q (24 * n) ∧ Span p.readable q (24 * n) ∧ q.toNat % 8 = 0)
    (notEmpty : len ≠ 0) (room : H.charge 96 ≤ H.room m)
    (next : ∀ t arr, Loading a g data len cap t →
      Restored p H a g I vm main q arr data len cap n m t.mem → Served p lib post t) :
    Served p lib post ⟨btcdRV64EngineStepBase + 480, r, m⟩ := by
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have code {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  refine Served.block (growCall step.2.2 step.1 jump.2.2 jump.1 read f.aligned own.read align
    top nil saved list) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, link, sp1, g1, a10, a11, a12, a13, a14, mem⟩
  dsimp only at at1 link sp1 g1 a10 a11 a12 a13 a14 mem
  subst pc m1
  have area (off size : Nat) (fits : off + size ≤ 296) :
      Span p.writable (a.sp + word off) size ∧ Span p.readable (a.sp + word off) size :=
    ⟨f.held.high f.held.write (by omega), f.held.high f.held.read (by omega)⟩
  refine grow.enter ⟨rfl, body.2.2, by dsimp only; rw [link]; decide, ⟨a11, a12, a13⟩,
    ⟨a14, desc.2.2⟩, desc.1, ?_, ?_, ?_⟩ room ?_
  · dsimp only
    rw [a10, sp1]
    exact ⟨array.1.mono f.safe, array.2⟩
  · dsimp only
    rw [sp1]
    exact area 8 40 (by decide)
  · dsimp only
    rw [a10, sp1]
    exact f.apart array.1 (by omega)
  rintro ⟨pc, r2, u⟩ reply
  have at2 := reply.pc.trans link
  have sp2 := reply.stack.trans sp1
  have g2 := reply.thread.trans (g1.trans thread)
  have size := reply.size
  have keep : StackArea.Step H ⟨a.sp, a.depth, 48⟩ (H.charge 96) m u := by
    have view := f.enter (d := a.depth) (top := 48) le_rfl (by omega)
    refine ⟨reply.grown, fun x safe off => reply.kept x (by dsimp only; rw [sp1]; exact safe) ?_⟩
    dsimp only
    rw [sp1]
    exact view.held.off_high off (le_refl 48)
  have copied := reply.copied
  dsimp only at at2 sp2 g2 size copied
  rw [a10] at copied
  subst pc
  have narrow (x : Word) (off : a.Off x) : StackArea.Off ⟨a.sp, a.depth, 48⟩ x := by
    unfold StackArea.Off at off ⊢
    dsimp only
    omega
  have same {b : Word} {k : Nat} (safe : Span (H.Safe a.sp m) b k) (off : Span a.Off b k) :
      readLE u b k = readLE m b k :=
    Taproot.read_kept (P := fun x => H.Safe a.sp m x ∧ a.Off x)
      (fun x mem => keep.kept x mem.1 (narrow x mem.2))
      ⟨safe.1, fun i hi => ⟨safe.2 i hi, off.2 i hi⟩⟩
  have fixed {b : Word} {k : Nat} (span : Span I b k) : readLE u b k = readLE m b k :=
    same (span.mono f.safe) (span.mono f.off)
  have field (off k : Nat) (fits : off + k ≤ 440) :
      readLE u (vm + word off) k = readLE m (vm + word off) k :=
    same (own.safe.field off k fits) (own.off.field off k fits)
  have slot (off : Nat) (low : off = 0 ∨ 48 ≤ off) (fits : off + 8 ≤ 296) :
      readLE u (a.sp + word off) 8 = readLE m (a.sp + word off) 8 := by
    rcases low with rfl | low
    · refine Taproot.read_kept (P := fun x => ∃ i, i < 8 ∧ x = a.sp + word i) ?_
        ⟨(area 0 8 (by decide)).2.1, fun i hi => ⟨i, hi, by simp [word]⟩⟩
      rintro x ⟨i, hi, rfl⟩
      refine reply.kept _ (by dsimp only; rw [sp1]; exact f.used.area.2 i (by omega)) ?_
      have := a.sp.isLt
      dsimp only
      rw [sp1, word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    exact frameKept f keep low (by omega)
  have wide : StackArea.Step H a (H.charge 96) m u :=
    ⟨keep.grown, fun x safe off => keep.kept x safe (narrow x off)⟩
  have f2 := GoFrame.stepped f wide
  have own2 := own.after wide.grown
  have items2 := items.after wide.grown
  have list2 := GoOwned.fresh f reply.read reply.write reply.fresh reply.live
  have listEngine := own.miss reply.fresh
  have listItems := items.miss reply.fresh
  have listAligned := reply.aligned
  dsimp only at list2 listEngine listItems listAligned
  generalize arrIs : r2 10 = arr at *
  have loaded {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Mapped t.1 t.2 u := l.now f2
  have text {b : Word} {k : Nat} (span : Span I b k) : DisjointRead arr 96 b k :=
    fun i hi => list2.apart _ (span.2 i hi)
  have front72 {b : Word} {k : Nat} (h : DisjointRead arr 96 b k) : DisjointRead arr 72 b k := by
    simpa using h.storeField 0 72 (by decide)
  have frame1 : DisjointRead vm 440 a.sp 296 := by
    simpa [word] using (own.frame f (off := 0) (l := 296) (by omega)).flip
  have frame2 : DisjointRead arr 96 a.sp 296 := by
    simpa [word] using (list2.frame f2 (off := 0) (l := 296) (by omega)).flip
  refine Served.block (restoreCall (n := n) (q := q) (room := word (n + 1)) (loaded step) step.1
    (code step.2.1) (front72 (text step.2.1)) read f.aligned own.read own.write align
    (front list2.write (by decide)) listAligned barrier.2.1 ((fixed barrier.1).trans barrier.2.2)
    ⟨(code barrier.1).storeField 128 24 (by decide), front72 (text barrier.1)⟩
    ⟨frame1, front72 frame2, front72 listEngine⟩ sp2
    ⟨arrIs, size⟩ ((slot 264 (by decide) (by decide)).trans saved)
    ⟨(slot 216 (by decide) (by decide)).trans redeem.1,
      (slot 96 (by decide) (by decide)).trans redeem.2.1,
      (slot 112 (by decide) (by decide)).trans redeem.2.2⟩
    ⟨(field 264 8 (by decide)).trans slice.1, (field 272 8 (by decide)).trans slice.2.1,
      (field 280 8 (by decide)).trans slice.2.2⟩ ?_ (by omega)) ?_
  · rw [word, BitVec.toNat_ofNat]
    omega
  rintro ⟨pc, r3, v⟩ ⟨at3, link3, sp3, g3, b10, b11, b12, mem⟩
  dsimp only at at3 link3 sp3 g3 b10 b11 b12 mem
  subst pc
  subst mem
  have stack2 : SliceAt u (vm + 288) main (word k) 1003 := by
    simp only [SliceAt, BitVec.add_assoc] at stack ⊢
    have s0 := field 288 8 (by decide)
    have s1 := field 296 8 (by decide)
    have s2 := field 304 8 (by decide)
    refine ⟨?_, s1.trans stack.2.1, s2.trans stack.2.2⟩
    exact s0.trans stack.1
  refine Served.block (replaceRun (more := 4) (data := data) (len := len) (cap := cap) f2 own2 align
    items2 mainAligned list2 apart listEngine listItems deep (by omega) set drop nip barrier link3
    (by decide) sp3 (g3.trans g2) b10 b11 b12 stack2 some_ old few source)
    fun ⟨pc, r4, z⟩ done => ?_
  obtain ⟨at4, sp4, g4, f4, grown4, ⟨f0, f1, f3⟩, ⟨l0, l1, l2⟩, olds, count, placed, fieldZ,
    slotZ⟩ := done
  dsimp only at at4 sp4 g4 f4 grown4 f0 f1 f3 l0 l1 l2 olds count placed fieldZ slotZ
  subst pc
  have loaded4 {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Mapped t.1 t.2 z := l.now f4
  refine Served.block (restored (loaded4 step) step.1 read f.aligned sp4
    ((slotZ 264 (by decide) (by omega)).trans
      ((slot 264 (by decide) (by decide)).trans saved))) ?_
  rintro ⟨pc, r5, z'⟩ ⟨at5, sp5, g5, engine5, same5⟩
  dsimp only at at5 sp5 g5 engine5 same5
  subst pc z'
  have i0 := (fieldZ 152 8 (by decide) (by decide) (by decide)).trans (field 152 8 (by decide))
  have i1 := (fieldZ 80 2 (by decide) (by decide) (by decide)).trans (field 80 2 (by decide))
  have head : SliceAt z (arr + word (24 * 2)) data len cap := by
    simp only [SliceAt, BitVec.add_assoc]
    exact ⟨l0, l1, l2⟩
  have vmArr : DisjointRead vm 440 arr (24 * 3) := by
    simpa using listEngine.flip.field 0 72 (by decide)
  refine Served.block (selectScript (k := 2) (c := 3) (loaded4 step) step.1 (code step.2.1)
    own.read own.write align engine5 (i0.trans index) f1 (by decide) (by decide) f0
    (i1.trans version) head notEmpty vmArr (front list2.read (by decide)) listAligned) ?_
  rintro ⟨pc, r6, y⟩ ⟨at6, sp6, g6, z1, z2, z3, d, l, c, last⟩
  dsimp only at at6 sp6 g6 z1 z2 z3 d l c last
  have byteY (x : Word) (far : 440 ≤ (x - vm).toNat) : y x = z x := by
    have one : Changes [(vm, 440)] z y := by
      rw [last]
      exact .store (List.mem_singleton_self _) (off := 168) (by decide) rfl _ _
    refine one x fun r mem => ?_
    obtain rfl := List.mem_singleton.mp mem
    exact far
  obtain ⟨f5, grown5⟩ := f4.quiet (fun x mine => byteY x (own2.records mine))
    fun x mem => byteY x (own.apart x mem)
  have grown : H.Grown 0 u y := by simpa using grown4.trans grown5
  have fieldY (off k : Nat) (fits : off + k ≤ 440) (far : off + k ≤ 168 ∨ 176 ≤ off) :
      readLE y (vm + word off) k = readLE z (vm + word off) k := by
    rw [last]
    refine DisjointRead.read_store (fun i hi => ?_) _ _
    have := own.read.1
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, show BitVec.toNat (168 : Word) = 168 from rfl]
    omega
  have outer {b : Word} {k : Nat} (gap : DisjointRead vm 440 b k) :
      readLE y b k = readLE z b k := by
    rw [last]
    exact (gap.storeField 168 8 (by decide)).read_store _ _
  refine next _ arr ⟨at6, sp6.trans sp5, ?_, ⟨z1, z2, z3⟩, d, l, c⟩
    ⟨f5, own2.after grown, items2.after grown, ⟨list2.after grown, listAligned, listEngine,
      listItems⟩, by simpa using wide.grown.trans grown, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
      ?_, ?_⟩
  · exact g6.trans (g5.trans g4)
  · exact (fieldY 128 8 (by decide) (by decide)).trans f0
  · exact (fieldY 136 8 (by decide) (by decide)).trans f1
  · exact (fieldY 144 8 (by decide) (by decide)).trans f3
  · rw [last]
    exact Scan.read_eight ..
  · exact (outer (listEngine.flip.field 48 8 (by decide))).trans l0
  · exact (outer (listEngine.flip.field 56 8 (by decide))).trans l1
  · exact (outer (listEngine.flip.field 64 8 (by decide))).trans l2
  · intro i hi
    have far := listEngine.flip i (by omega)
    rw [list.1]
    exact (byteY _ far).trans ((olds i hi).trans (copied i hi))
  · refine (fieldY 296 8 (by decide) (by decide)).trans ?_
    rw [BitVec.add_assoc] at count
    exact count
  · intro j lt x mem'
    obtain ⟨fits, -, eq⟩ := small_x mem'
    have e : main + word (24 * j) + x = main + word (24 * j + x.toNat) := by
      conv_lhs => rw [eq]
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    have e' : q + word (24 * j) + x = q + word (24 * j + x.toNat) := by
      conv_lhs => rw [eq]
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    have h := placed j lt x mem'
    rw [e, e'] at h ⊢
    exact (outer (apart.flip.field _ 8 (by omega))).trans h
  · intro off k fits x1 x2 x3
    exact (fieldY off k fits x2).trans ((fieldZ off k fits x1 x3).trans (field off k fits))
  · intro off lo fits
    exact (outer (frame1.field off 8 fits)).trans ((slotZ off lo (by omega)).trans
      (slot off lo fits))

end BtcLean.Impl.ISA.RV64.ScriptHash
