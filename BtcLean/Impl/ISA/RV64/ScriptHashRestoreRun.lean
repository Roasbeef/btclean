import BtcLean.Impl.ISA.RV64.GrowList
import BtcLean.Impl.ISA.RV64.SavedStackSet
import BtcLean.Impl.ISA.RV64.ScriptHashAppend
import BtcLean.Impl.ISA.RV64.ScriptHashRestored
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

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

/-- Steps that spare the inputs and the runtime's records keep the frame. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.quiet {start : Memory} (f : GoFrame p H a g I start m)
    (records : ∀ x, H.records x → heap x = m x) (same : ∀ x, I x → heap x = m x) :
    GoFrame p H a g I start heap ∧ H.Grown 0 m heap := by
  have grown : H.Grown 0 m heap := .plain records
  exact ⟨{ f with
    used := ⟨⟨f.used.area.1, fun i hi => (f.used.area.2 i hi).grown grown⟩,
      fun x low high => grown.live x (f.used.whole x low high)⟩
    same := fun x mem => (same x mem).trans (f.same x mem)
    safe := fun x mem => (f.safe x mem).grown grown }, grown⟩

/-- The runtime's records lie outside every object of the routine. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.records {o x : Word} {size : Nat}
    (own : GoOwned p H a I o size m) (mine : H.records x) : size ≤ (x - o).toNat := by
  by_contra! inside
  have bad := (own.safe.2 _ inside).user
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad mine

/-- A range outside the area misses the frames of a callee. -/
theorem belowFrame {b : Word} {k size deep : Nat} (held : StackArea.Held p H a)
    (span : Span a.Off b k) (room : deep ≤ a.depth) (fits : size ≤ deep + a.top) :
    DisjointRead (a.sp - word deep) size b k :=
  fun i hi => held.off_low (span.2 i hi) room fits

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
    ⟨code barrier.1, front72 (text barrier.1)⟩ ⟨frame1, front72 frame2, front72 listEngine⟩ sp2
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
  have byte (x : Word) (far : 440 ≤ (x - vm).toNat) (miss : 24 ≤ (x - (arr + word 48)).toNat) :
      v x = u x := by
    rw [mem]
    have one : Changes [(vm, 440), (arr + word 48, 24)] u (appended u vm arr 4 data len cap) := by
      have engine : (vm, 440) ∈ [(vm, 440), (arr + word 48, 24)] := List.mem_cons_self
      have second : (arr + word 48, 24) ∈ [(vm, 440), (arr + word 48, 24)] :=
        List.mem_cons_of_mem _ (by simp)
      refine .trans ?_ (.store second (off := 0) (by decide) (BitVec.add_zero _).symm _ _)
      refine .trans ?_ (.store second (off := 16) (by decide) (BitVec.add_assoc arr 48 16).symm _ _)
      refine .trans ?_ (.store second (off := 8) (by decide) (BitVec.add_assoc arr 48 8).symm _ _)
      refine .trans ?_ (.store engine (off := 136) (by decide) rfl _ _)
      refine .trans ?_ (.store engine (off := 128) (by decide) rfl _ _)
      exact .store engine (off := 144) (by decide) rfl _ _
    refine one x fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact far
    exact miss
  have small {x : Word} (h : 96 ≤ (x - arr).toNat) : 24 ≤ (x - (arr + word 48)).toNat := by
    rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨f3, grown3⟩ := f2.quiet
    (fun x mine => byte x (own2.records mine) (small (list2.records mine)))
    fun x mem => byte x (own2.apart x mem) (small (list2.apart x mem))
  have down : a.sp - word 304 + 304 = a.sp := BitVec.sub_add_cancel _ _
  have low := f.held.deep
  have base : (a.sp - word 304).toNat = a.sp.toNat - 304 := StackArea.below_nat (by omega)
  have write := f.held.low (k := 304) (n := 336) f.held.write deep (by omega)
  have reads := f.held.low (k := 304) (n := 336) f.held.read deep (by omega)
  have align3 : (a.sp - word 304).toNat % 8 = 0 := by have := f.aligned; omega
  have below336 {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 304) 336 b k := belowFrame f.held span deep (by omega)
  have below208 {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 304) 208 b k := belowFrame f.held span deep (by omega)
  have off {b : Word} {k : Nat} (span : Span I b k) : Span a.Off b k := span.mono f.off
  have length {b : Word} {k : Nat} (h : DisjointRead vm 440 b k) :
      DisjointRead (vm + 288 + 8) 8 b k := by
    rw [BitVec.add_assoc]
    exact h.storeField 296 8 (by decide)
  have even : (vm + 288).toNat % 8 = 0 := by
    have := own.read.1
    rw [BitVec.toNat_add]
    change (vm.toNat + 288) % 2 ^ 64 % 8 = 0
    omega
  have engine := own.read.field 288 24 (by decide)
  have engineOff := own.off.field 288 24 (by decide)
  have headers : 24 * k ≤ 24 * 1003 := by omega
  have site : Site p (a.sp - word 304) (vm + 288) main (r3 27) k := by
    rw [g3, g2]
    refine ⟨drop.1, ⟨below208 (off drop.2.1), length (code drop.2.1)⟩, nip.1,
      ⟨below208 (off nip.2.1), length (code nip.2.1)⟩, front write (by decide),
      front reads (by decide), align3, ⟨⟨f.guard.1, f.guard.2.1⟩, below208 (off f.guard.2.2),
        length (code f.guard.2.2)⟩, ⟨engine, even, ?_⟩, below208 engineOff,
      ⟨front items.read headers, mainAligned⟩, below208 (front items.off headers)⟩
    exact Spend.rvSlot (off := 8) (own.write.field 288 24 (by decide)) even (by decide) (by decide)
      (by decide)
  have fixed3 {b : Word} {k : Nat} (span : Span I b k) : readLE v b k = readLE m b k :=
    f3.read span
  have loaded3 {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Mapped t.1 t.2 v := l.now f3
  have byteEngine (off k : Nat) (fits : off + k ≤ 440) (far : off + k ≤ 128 ∨ 152 ≤ off) :
      readLE v (vm + word off) k = readLE m (vm + word off) k := by
    refine Eq.trans ?_ (field off k fits)
    rw [mem]
    have gap := (front72 listEngine).field off k fits
    have away (d : Nat) (hd : d + 8 ≤ off ∨ off + k ≤ d) (hd2 : d + 8 ≤ 440) :
        DisjointRead (vm + BitVec.ofNat 64 d) 8 (vm + word off) k := by
      intro i hi
      have := own.read.1
      rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    exact ((gap.storeField 48 8 (by decide)).read_store _ _).trans
      (((gap.storeField 64 8 (by decide)).read_store _ _).trans
      (((gap.storeField 56 8 (by decide)).read_store _ _).trans
      (((away 136 (by omega) (by decide)).read_store _ _).trans
      (((away 128 (by omega) (by decide)).read_store _ _).trans
      ((away 144 (by omega) (by decide)).read_store _ _)))))
  have itemsText {b : Word} {k : Nat} (span : Span I b k) : DisjointRead main (24 * n) b k := by
    have h : DisjointRead main (24 * 1003) b k := fun i hi => items.apart _ (span.2 i hi)
    simpa using h.storeField 0 (24 * n) (by omega)
  have itemsEngine : DisjointRead main (24 * n) vm 440 := by
    simpa using apart.storeField 0 (24 * n) (by omega)
  have s0 := byteEngine 288 8 (by decide) (by decide)
  have s1 := byteEngine 296 8 (by decide) (by decide)
  have s2 := byteEngine 304 8 (by decide) (by decide)
  obtain ⟨k0, k1, k2⟩ := stack
  simp only [BitVec.add_assoc] at k0 k1 k2
  refine Served.block (setStack_run (w := a.sp - word 304) (k := k) (n := n) (q := main)
    (data := q) (cap := 1003) (loaded3 set) set.1 site (loaded3 drop) (loaded3 nip)
    (below336 (off set.2.1)) (below336 (off drop.2.1)) (below336 (off nip.2.1))
    (sp3.trans down.symm) b10 b11 b12 write reads ?_ ?_ ?_ some_ old (by omega) ?_ ?_
    (below336 engineOff) barrier.2.1 ((fixed3 barrier.1).trans barrier.2.2) source.2.1 source.2.2
    (front items.write (by omega)) ?_ ?_ ?_ ?_ ?_) ?_
  · rw [g3, g2]
    exact below336 (off f.guard.2.2)
  · rw [g3, g2, fixed3 f.guard.2.2, BitVec.toNat_add, base]
    have := f.bound
    have := a.sp.isLt
    change _ < (a.sp.toNat - 304 + 128) % 2 ^ 64
    omega
  · rw [link3]
    decide
  · exact few.trans (by decide)
  · simp only [BitVec.add_assoc]
    refine ⟨?_, s1.trans k1, s2.trans k2⟩
    exact s0.trans k0
  · exact ⟨itemsText set.2.1, length (code set.2.1)⟩
  · exact ⟨below336 (off barrier.1), itemsText barrier.1, length (code barrier.1)⟩
  · exact itemsEngine.field 288 24 (by decide)
  · exact (below336 (front items.off (by omega))).flip
  · exact ⟨below336 (off source.1), itemsText source.1, length (code source.1)⟩
  rintro ⟨pc, r4, z⟩ ⟨at4, sp4, g4, count, rest, placed, outerZ⟩
  dsimp only at at4 sp4 g4 count rest placed outerZ
  rw [link3] at at4
  rw [down] at sp4 outerZ
  subst pc
  have byteZ (x : Word) (away : a.Off x) (far : 440 ≤ (x - vm).toNat)
      (miss : 24 * n ≤ (x - main).toNat) : z x = v x := by
    have at_ {b : Word} {size : Nat} (h : size ≤ (x - b).toNat) : DisjointRead b size x 1 := by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using h
    have same := rest x 1 (at_ (f.held.off_low away deep (by omega))) (length (at_ far)) (at_ miss)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  have big {x : Word} (h : 24 * 1003 ≤ (x - main).toNat) : 24 * n ≤ (x - main).toNat := by omega
  obtain ⟨f4, grown4⟩ := f3.quiet
    (fun x mine => byteZ x (f.held.records x mine) (own2.records mine) (big (items2.records mine)))
    fun x mem => byteZ x (f.off x mem) (own.apart x mem) (big (items.apart x mem))
  have slotZ (off : Nat) (low : off = 0 ∨ 48 ≤ off) (fits : off + 8 ≤ 296) :
      readLE z (a.sp + word off) 8 = readLE m (a.sp + word off) 8 := by
    have clear (low : 48 ≤ off) :
        DisjointRead (a.sp - word 304) 336 (a.sp + word off) 8 := by
      have := f.held.base f.held.read |>.1
      intro i hi
      rw [BitVec.toNat_sub, base, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
    have engine := own.frame f (off := off) (l := 8) (by omega) |>.flip
    have headers : DisjointRead main (24 * n) (a.sp + word off) 8 := by
      simpa using (items.frame f (off := off) (l := 8) (by omega)).flip.storeField 0 (24 * n)
        (by omega)
    have same : readLE z (a.sp + word off) 8 = readLE v (a.sp + word off) 8 := by
      rcases low with rfl | low
      · simpa [word] using outerZ
      exact rest _ _ (clear low) (length engine) headers
    refine same.trans (Eq.trans ?_ (slot off low fits))
    exact Taproot.read_kept (P := fun x => 440 ≤ (x - vm).toNat ∧ 96 ≤ (x - arr).toNat)
      (fun x mem => byte x mem.1 (small mem.2))
      ⟨(area off 8 fits).2.1, fun i hi => ⟨engine i hi, by
        have h := (list2.frame f2 (off := off) (l := 8) (by omega)).flip
        exact h i hi⟩⟩
  have fieldZ (off k : Nat) (fits : off + k ≤ 440) (far : off + k ≤ 296 ∨ 304 ≤ off) :
      readLE z (vm + word off) k = readLE v (vm + word off) k := by
    refine rest _ _ (below336 (own.off.field off k fits)) (fun i hi => ?_)
      (itemsEngine.field off k fits)
    have := own.read.1
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show BitVec.toNat (288 : Word) = 288 from rfl, show BitVec.toNat (8 : Word) = 8 from rfl]
    omega
  have listZ (off : Nat) (fits : off + 8 ≤ 96) :
      readLE z (arr + word off) 8 = readLE v (arr + word off) 8 := by
    have headers : DisjointRead main (24 * n) arr 96 := by
      simpa using listItems.flip.storeField 0 (24 * n) (by omega)
    exact rest _ _ (below336 (list2.off.field off 8 fits))
      (length (listEngine.flip.field off 8 fits)) (headers.field off 8 fits)
  have loaded4 {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Mapped t.1 t.2 z := l.now f4
  refine Served.block (restored (loaded4 step) step.1 read f.aligned sp4
    ((slotZ 264 (by decide) (by decide)).trans saved)) ?_
  rintro ⟨pc, r5, z'⟩ ⟨at5, sp5, g5, engine5, same5⟩
  dsimp only at at5 sp5 g5 engine5 same5
  subst pc z'
  have entry (d : Nat) (fits : d + 8 ≤ 440) : DisjointRead arr 96 (vm + word d) 8 :=
    listEngine.field d 8 fits
  have v0 : readLE v (vm + word 128) 8 = arr := by
    have gap := entry 128 (by decide)
    rw [mem]
    refine ((gap.storeField 48 8 (by decide)).read_store _ _).trans
      (((gap.storeField 64 8 (by decide)).read_store _ _).trans
      (((gap.storeField 56 8 (by decide)).read_store _ _).trans ?_))
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  have v1 : readLE v (vm + word 136) 8 = 3 := by
    have gap := entry 136 (by decide)
    rw [mem]
    refine ((gap.storeField 48 8 (by decide)).read_store _ _).trans
      (((gap.storeField 64 8 (by decide)).read_store _ _).trans
      (((gap.storeField 56 8 (by decide)).read_store _ _).trans ?_))
    simp (disch := decide) only [Scan.read_eight, word, BitVec.ofNat_eq_ofNat]
  have v2 : readLE v (vm + word 144) 8 = 4 := by
    have gap := entry 144 (by decide)
    rw [mem]
    refine ((gap.storeField 48 8 (by decide)).read_store _ _).trans
      (((gap.storeField 64 8 (by decide)).read_store _ _).trans
      (((gap.storeField 56 8 (by decide)).read_store _ _).trans ?_))
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  have e0 : readLE v (arr + word 48) 8 = data := by
    rw [mem]
    exact Scan.read_eight ..
  have e1 : readLE v (arr + word 56) 8 = len := by
    rw [mem, appended]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  have e2 : readLE v (arr + word 64) 8 = cap := by
    rw [mem, appended]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  have i0 := (fieldZ 152 8 (by decide) (by decide)).trans
    (byteEngine 152 8 (by decide) (by decide))
  have i1 := (fieldZ 80 2 (by decide) (by decide)).trans (byteEngine 80 2 (by decide) (by decide))
  have f0 := (fieldZ 128 8 (by decide) (by decide)).trans v0
  have f1 := (fieldZ 136 8 (by decide) (by decide)).trans v1
  have l0 := (listZ 48 (by decide)).trans e0
  have l1 := (listZ 56 (by decide)).trans e1
  have l2 := (listZ 64 (by decide)).trans e2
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
  have grown : H.Grown 0 u y := by simpa using (grown3.trans grown4).trans grown5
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
  · exact g6.trans (g5.trans (g4.trans (g3.trans g2)))
  · exact (fieldY 128 8 (by decide) (by decide)).trans f0
  · exact (fieldY 136 8 (by decide) (by decide)).trans f1
  · exact (fieldY 144 8 (by decide) (by decide)).trans
      ((fieldZ 144 8 (by decide) (by decide)).trans v2)
  · rw [last]
    exact Scan.read_eight ..
  · exact (outer (listEngine.flip.field 48 8 (by decide))).trans l0
  · exact (outer (listEngine.flip.field 56 8 (by decide))).trans l1
  · exact (outer (listEngine.flip.field 64 8 (by decide))).trans l2
  · intro i hi
    have far := listEngine.flip i (by omega)
    have inside : 24 ≤ (arr + word i - (arr + word 48)).toNat := by
      rw [← BitVec.sub_sub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_sub, word, word,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [list.1]
    exact (byteY _ far).trans ((byteZ _ (list2.off.2 i (by omega)) far
      (big (listItems.flip i (by omega)))).trans ((byte _ far inside).trans (copied i hi)))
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
    exact (outer (apart.flip.field _ 8 (by omega))).trans
      (h.trans (fixed3 (source.1.field _ 8 (by omega))))
  · intro off k fits x1 x2 x3
    exact (fieldY off k fits x2).trans ((fieldZ off k fits x3).trans (byteEngine off k fits x1))
  · intro off lo fits
    exact (outer (frame1.field off 8 fits)).trans (slotZ off lo fits)

end BtcLean.Impl.ISA.RV64.ScriptHash
