import BtcLean.Impl.ISA.ChangesSplit
import BtcLean.Impl.ISA.RV64.CoreEvalLower
import BtcLean.Impl.ISA.RV64.CoreEvalPushMoved

/-!
  # A call that pushes a copy of a vector on RV64

  A handler has a vector in its frame and calls the push function. The stack
  has room for one more header.

  Checked claims:
  * `Loaded.pushRoom`: after the call the stack has a copy of the vector on
    top, and the vector is unchanged. One request for storage is used.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m m0 heap : Memory} {cell old out t back slot b guard : Word} {E : EvalCall}
  {mine news rs : List (Word × Nat)} {i k n room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {vs : List Spare} {g r : Nat → Word} {u : State} {post : State → Prop}

/-- What follows the call. -/
def PushDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (out : Word) (cap : Nat) (rows : List StackRow) (vs : List Spare) (bytes : List UInt8)
    (g : Nat → Word) (back : Word) : Prop :=
  ∀ v a, CallSite E.sp g back v →
    Loaded H S base start E mine k v.mem n old room last out cap
      (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] → Served p lib post v

/-- The range of the words that the function saves. -/
private def keptRange (E : EvalCall) : Word × Nat := (E.sp + 18446744073709551512#64, 104)

/-- Changes elsewhere keep these words. -/
private theorem saved_changes (saves : Slots m E.sp (pushSaved g guard back))
    (keep : Changes rs m heap) (gap : ∀ q ∈ rs, Apart q (keptRange E)) :
    Slots heap E.sp (pushSaved g guard back) :=
  saves.changes keep (Clear.apart (r := keptRange E) gap) (by simp [pushSaved, keptRange])

/-- They are on the shared stack. -/
private theorem kept_inside (fixed : EvalFixed p H lib S base start cell E) :
    Part (keptRange E) S := fixed.frame.slot _ _ (by decide)

/-- The epilogue returns to the handler. -/
private theorem pushReturn (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h0 : Loaded H S base start E mine i m0 n old room last out cap rows vs [])
    (h : Stage H S base start E mine k m n old room last out cap
      (rows ++ [⟨b, bytes.length, bytes⟩]) (vs.flatMap Spare.blocks))
    (trail : HeapTrail H (appendRanges E out cap []) m0 m news)
    (hold : Regs (pushLive g E.sp (nextPlace out rows) E.vec cell (E.sp + slot)) r)
    (saves : Slots m E.sp (pushSaved g (readLE base cell 8) back)) (even : back.toNat % 2 = 0)
    (top : g 2 = E.sp)
    (next : PushDone p H lib post S base start E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post ⟨coreRV64StackPushBase + 144, r, m⟩ := by
  obtain ⟨w, path, pc, mem, kept⟩ := helperLeave (helpers.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) (fixed.frame.seen fixed.ses h.work) hold even saves top
  refine .code path (next w b ⟨pc, (kept 2 (by simp)).trans top, fun j own =>
    kept j (List.mem_cons_of_mem _ own)⟩ (mem ▸ ?_))
  exact h0.added (os := []) (spill := []) fixed ⟨by simp, by simp⟩ h trail.keeps

/-- From the new block to the return. -/
private theorem pushContents (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h0 : Loaded H S base start E mine i m0 n old room last out cap rows vs [])
    (h : Stage H S base start E mine k m n old room last out cap rows
      (scriptBlocks b bytes.length ++ vs.flatMap Spare.blocks))
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520) (some : rows.length < cap)
    (null : bytes.length = 0 ↔ b = 0)
    (trail : HeapTrail H (appendRanges E out cap []) m0 m (scriptBlocks b bytes.length))
    (hold : Regs (pushLive g E.sp (nextPlace out rows) E.vec cell (E.sp + slot)) r)
    (block : r 15 = b) (count : r 19 = word bytes.length)
    (saves : Slots m E.sp (pushSaved g (readLE base cell 8) back)) (even : back.toNat % 2 = 0)
    (top : g 2 = E.sp)
    (next : PushDone p H lib post S base start E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post ⟨coreRV64StackPushBase + 92, r, m⟩ := by
  have source := h0.item fixed _ mem
  dsimp only at source
  have now := source.kept (os := []) (by simp) trail.keeps
  have ranges := h.appendRoom fixed some source
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have area := kept_inside fixed
  have placeKept : Apart (nextPlace out rows, 24) (keptRange E) := outer.mono_right area
  have endKept : Apart (E.vec + 8#64, 8) (keptRange E) :=
    ((fixed.apart.mono (E.slot _ _ (by decide))).mono_right (vecEnd E)).symm
  have ownBlock (pos : bytes.length ≠ 0) :
      (b, bytes.length) ∈ scriptBlocks b bytes.length ++ vs.flatMap Spare.blocks :=
    List.mem_append_left _ (by rw [blocks_some pos]; exact List.mem_singleton_self _)
  have blockKept (pos : bytes.length ≠ 0) : Apart (b, bytes.length) (keptRange E) :=
    (h.tempAway (ownBlock pos)).mono_right area
  by_cases few : bytes.length ≤ 1
  · have byte : bytes.length = 1 → DataAccess p.readable t 1 ∧ DataAccess p.writable b 1 ∧
        Apart (b, 1) (E.vec, 24) ∧ Apart (b, 1) (nextPlace out rows, 24) ∧
        Apart (nextPlace out rows, 24) (t, 1) := by
      intro one
      have pos : bytes.length ≠ 0 := by omega
      have away := h.tempAway (ownBlock pos)
      have write := fixed.ses.writable h.work (r := (b, bytes.length)) ⟨_, List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
          (ownBlock pos)))), .refl⟩
      have place := others _ (List.mem_append_right _ (List.mem_append_right _ (ownBlock pos)))
      obtain ⟨-, part, -⟩ := nextPlace_inside h some
      have clear := (source.contentsClear (out, 24 * cap) (by
        simp [growRanges, blocks_some (show 24 * cap ≠ 0 by omega)])).mono part
      have read := source.contents
      rw [one] at away write place clear read
      exact ⟨⟨Nat.mod_one _, read⟩, ⟨Nat.mod_one _, write⟩, away.mono_right fixed.inside,
        place.symm, clear⟩
    obtain ⟨z, path, keep, first, end_, stop, last_, copied, hold2, pc⟩ := helperStore (b := b)
      (helpers.work fixed.ses h.work) hold block count few ranges.vecRead ranges.vecWrite
      ranges.vecEven h.stack.last ranges.write ranges.even ranges.itemRead ranges.itemEven now.1
      now.2.1 ranges.vec.symm ranges.itemPlace byte
    refine .code path ?_
    obtain ⟨mid, keep1, keep2, equal⟩ := keep.split
    have saves2 : Slots z.mem E.sp (pushSaved g (readLE base cell 8) back) := by
      refine saved_changes saves keep (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr
        ⟨placeKept, List.forall_mem_singleton.mpr endKept⟩⟩)
      by_cases none : bytes.length = 0
      · exact fun x hit => absurd hit (by simp [Hits, none])
      · exact blockKept none
    have finish (data : ShaReply.argument mid b (word bytes.length) = bytes)
        (h2 : Stage H S base start E mine k mid n old room last out cap rows
          (scriptBlocks b bytes.length ++ vs.flatMap Spare.blocks))
        (trail2 : HeapTrail H (appendRanges E out cap []) m0 mid (scriptBlocks b bytes.length)) :
        Served p lib post z := by
      have done := h2.publish (os := []) fixed some keep2 (by simp) (by simp) first end_ stop rfl
        null short data last_
      have trail3 := h2.lowerTrail fixed trail2 some keep2 (by simp)
      obtain ⟨zpc, zr, zm⟩ := z
      dsimp only at *
      subst pc
      exact pushReturn helpers fixed h0 done trail3 hold2 saves2 even top next
    by_cases none : bytes.length = 0
    · have same : mid = m := funext fun x => keep1 x (outside_iff.mpr
        (List.forall_mem_singleton.mpr (by simp [Hits, none])))
      exact finish (by simp [ShaReply.argument, word, List.length_eq_zero_iff.mp none])
        (same ▸ h) (same ▸ trail)
    · obtain one : bytes.length = 1 := by omega
      have h' := h
      rw [blocks_some none] at h'
      have trail' := trail
      rw [blocks_some none] at trail'
      refine finish ?_ (by
        rw [blocks_some none]
        exact h'.fill (os := []) fixed keep1 (by simp) (by simp)) (by
        rw [blocks_some none]
        exact h'.lowerTrail fixed trail' some keep1 (by simp))
      have data := now.2.2
      rw [one, slice_one] at data ⊢
      rw [← data, equal b (by simp [Hits, one]), copied one]
  have none : bytes.length ≠ 0 := by omega
  obtain ⟨z, path, memZ, holdZ, countZ, pc, link, x10, x11, x12⟩ := pushHead (b := b)
    (helpers.work fixed.ses h.work) hold block count (by omega) short ranges.write ranges.even
    ranges.itemRead ranges.itemEven ranges.itemPlace now.1 now.2.1
  refine .code path ?_
  obtain ⟨keepZ, first, stop, -⟩ := (h.appending fixed ⟨now.1, now.2.1⟩).headed ranges memZ
  have h1 := h.placed (os := []) fixed some keepZ (by simp) (by simp)
  have trail1 := h.lowerTrail fixed trail some keepZ (by simp [nextPlace, placeAt])
  have saves1 := saved_changes saves keepZ (List.forall_mem_singleton.mpr placeKept)
  rw [blocks_some none] at h1 trail1
  have topZ := (pushLive_all holdZ).1
  refine h1.copyLower fixed ⟨pc, rfl, link, topZ, fun _ _ => rfl⟩ (by decide) (by omega) x10 x11
    x12 source.contents source.contentsAway fun w site x10W keepW same h2 => ?_
  have low : Part (callRange (lowerSp E)) S := (lower_frame fixed).slot _ _ (by decide)
  have trail2 := h1.lowerTrail fixed trail1 some keepW (by simp [lower_grow])
  have inside : ∀ q ∈ [(b, bytes.length), callRange (lowerSp E)],
      Part q S ∨ q ∈ (b, bytes.length) :: vs.flatMap Spare.blocks :=
    List.forall_mem_cons.mpr ⟨.inr List.mem_cons_self, List.forall_mem_singleton.mpr (.inl low)⟩
  have read0 := h1.placeRead some keepW inside 0#64 8 (by decide)
  rw [BitVec.add_zero] at read0
  have read16 := h1.placeRead some keepW inside 16#64 8 (by decide)
  have saves2 := saved_changes saves1 keepW (List.forall_mem_cons.mpr ⟨blockKept none,
    List.forall_mem_singleton.mpr (lower_range (E := E) ▸ SlotsApart.spots
      (r := (18446744073709547408#64, 4096)) (s := (18446744073709551512#64, 104)) (by decide))⟩)
  have holdW : Regs (pushLive g E.sp (nextPlace out rows) E.vec cell (E.sp + slot)) w.regs := by
    obtain ⟨a2, a3, a4, a8, a9, a18, a22, a26, a27⟩ := pushLive_all holdZ
    obtain ⟨k3, k4, k8, k9, k18, -, -, -, k22, -, -, -, k26, k27⟩ := saved_all.mp site.kept
    simp [Regs, pushLive, site.top, *]
  obtain ⟨y, path, memY, holdY, pcY⟩ := pushTail (b := b) (helpers.work fixed.ses h2.work) holdW
    x10W ((site.kept 19 (by simp [saved])).trans countZ) ranges.vecRead ranges.vecWrite
    ranges.vecEven h2.stack.last ranges.write ranges.even
  rw [← site.pc] at path
  refine .code path ?_
  obtain ⟨keepY, written⟩ := Appending.written ranges (read0.trans first) (read16.trans stop) memY
  have data := same.trans (source.kept (os := []) (by simp) trail1.keeps).2.2
  have h2' : Stage H S base start E mine k w.mem n old room last out cap rows
      (scriptBlocks b bytes.length ++ vs.flatMap Spare.blocks) := by
    rw [blocks_some none]
    exact h2
  have done := h2'.publish (os := []) fixed some keepY (by simp) (by simp) written.1 written.2.1
    written.2.2.1 rfl null short data written.2.2.2
  have trail3 := h2.lowerTrail fixed trail2 some keepY (by simp [nextPlace, placeAt])
  have saves3 := saved_changes saves2 keepY (List.forall_mem_cons.mpr ⟨placeKept,
    List.forall_mem_singleton.mpr endKept⟩)
  obtain ⟨ypc, yr, ym⟩ := y
  dsimp only at *
  subst pcY
  exact pushReturn helpers fixed h0 done trail3 holdY saves3 even top next

/-- A call puts a copy of one of the vectors on top of the stack. -/
theorem Loaded.pushRoom (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs [])
    (mem : ⟨slot, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520) (some : rows.length < cap)
    (call : Calling E.sp g m0 coreRV64StackPushBase back u) (even : back.toNat % 2 = 0)
    (dst : u.regs 10 = E.vec) (src : u.regs 11 = E.sp + slot)
    (next : PushDone p H lib post S base start E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post u := by
  have source := h.item fixed _ mem
  dsimp only at source
  have ranges := h.stage.appendRoom fixed some source
  obtain ⟨outer, others⟩ := nextPlace_apart h.stage some
  have area := kept_inside fixed
  have placeKept : Apart (nextPlace out rows, 24) (keptRange E) := outer.mono_right area
  have next' : PushDone p H lib post S base start E mine k n old room last out cap rows vs bytes
      u.regs back := fun v a site rest => next v a ⟨site.pc, site.top,
    fun j own => (site.kept j own).trans (call.kept j own)⟩ rest
  obtain ⟨z, path, pc, keep, saves, hold, x10, x11, -⟩ := pushSpill (r := u.regs)
    (helpers.work fixed.ses h.stage.work) ranges.room (fixed.frame.seen fixed.ses h.stage.work)
    call.top dst src call.link ranges.vecRead ranges.vecEven fixed.apart.reads h.stage.stack.last
    h.stage.stack.stop
  rw [← call.pc] at path
  refine .code path ?_
  replace pc := pc.trans (ite_eq_right (nextPlace_ne h.stage some))
  have h1 := h.stage.changes (os := pushSlots) fixed keep (by decide) (by decide)
  have trail1 : HeapTrail H (appendRanges E out cap []) u.mem z.mem [] := by
    refine h.stage.lowerTrail fixed .start some keep fun q own => .inr (.inl ?_)
    have : ∀ o ∈ pushSlots, Part (E.sp + o.1, o.2) (growRange (E.sp - 112#64)) := by
      have at_ : E.sp = E.sp - 112#64 + 112#64 := (BitVec.sub_add_cancel _ _).symm
      intro o mem
      conv => lhs; rw [at_, BitVec.add_assoc]
      exact growRange_slot _ _ (by revert o; decide)
    obtain ⟨o, mem, rfl⟩ := List.mem_map.mp own
    exact this o mem
  have now := source.kept (os := []) (by simp) trail1.keeps
  obtain ⟨y, path, keepY, holdY, rest⟩ := pushAsk (r := z.regs)
    (helpers.work fixed.ses h1.work) hold x11 ranges.write ranges.even ranges.itemRead
    ranges.itemEven now.1 now.2.1 short
  rw [← pc] at path
  refine .code path ?_
  have h2 := h1.placed (os := []) fixed some keepY (by simp) (by simp)
  have trail2 := h1.lowerTrail fixed trail1 some keepY (by simp [nextPlace])
  have saves2 := saved_changes saves keepY (List.forall_mem_singleton.mpr placeKept)
  by_cases none : bytes.length = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pcY, r15, r19⟩ := rest
    have blocks : scriptBlocks 0 bytes.length = [] := ite_eq_left none
    obtain ⟨ypc, yr, ym⟩ := y
    dsimp only at *
    subst pcY
    exact pushContents (b := 0) helpers fixed h (by rw [blocks]; exact h2.fewer) mem short some
      (by simp [none]) (by rw [blocks]; exact trail2) holdY r15 (by rw [r19, none]; rfl) saves2 even
      call.top next'
  rw [ite_eq_right none] at rest
  obtain ⟨pcY, link, r10, r19⟩ := rest
  refine h2.askLower fixed ⟨pcY, rfl, link, (pushLive_all holdY).1, fun _ _ => rfl⟩ (by decide) r10
    (by omega) (by unfold heapLimit; omega) fun v site effect h3 => ?_
  have trail3 := trail2.grant effect (List.forall_mem_singleton.mpr
    ⟨growRange (E.sp - 112#64), by simp [appendRanges, growRanges], lower_grow⟩)
  have blocks : scriptBlocks (v.regs 10) bytes.length = [(v.regs 10, bytes.length)] :=
    blocks_some none
  have saves3 : Slots v.mem E.sp (pushSaved u.regs (readLE base cell 8) back) :=
    saves2.keeps effect.keeps (h2.work.owned (r := keptRange E) ⟨S, List.mem_cons_self, area⟩)
      (Clear.apart (r := keptRange E) (List.forall_mem_singleton.mpr (lower_range (E := E) ▸
        SlotsApart.spots (r := (18446744073709547408#64, 4096))
          (s := (18446744073709551512#64, 104)) (by decide))))
      (by simp [pushSaved, keptRange])
  obtain ⟨-, path, rfl⟩ := helperTaken (r := v.regs) (helpers.work fixed.ses h3.work)
  rw [← site.pc] at path
  refine .code path (pushContents (b := v.regs 10) helpers fixed h (by rw [blocks]; exact h3) mem
    short some ⟨fun eq => absurd eq none, fun eq => absurd eq effect.nonzero⟩
    (by rw [blocks]; exact trail3) ?_ (by simp [put_apply]) ?_ saves3 even call.top next')
  · obtain ⟨a2, a3, a4, a8, a9, a18, a22, a26, a27⟩ := pushLive_all holdY
    obtain ⟨k3, k4, k8, k9, k18, -, -, -, k22, -, -, -, k26, k27⟩ := saved_all.mp site.kept
    simp [Regs, pushLive, put_apply, nextPlace, site.top, *]
  · simp [put_apply, site.kept 19 (by simp [saved]), r19]

end BtcLean.Impl.ISA.RV64.CoreEval
