import BtcLean.Impl.ISA.X86.InterpreterBelow
import BtcLean.Impl.ISA.X86.InterpreterDrafted
import BtcLean.Impl.ISA.X86.InterpreterDupCopy
import BtcLean.Impl.ISA.X86.InterpreterPushCopyCode
import BtcLean.Impl.ISA.X86.InterpreterPushFit

/-!
  # A call that pushes a copy of a vector on x86-64

  A handler has a vector in its frame and calls the push function. The stack
  has room for one more header.

  Checked claims:
  * `Loaded.pushRoom`: after the call the stack has a copy of the vector on
    top, and the vector is unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m0 m heap : Memory} {fs old out t c x back slot : Word} {E : EvalCall}
  {mine more rs : List (Word × Nat)} {k n room cap : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare}
  {g r : Nat → Word} {f : Flags} {u : State} {post : State → Prop}

/-- What follows the call. -/
def PushDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (out : Word) (cap : Nat) (rows : List StackRow) (vs : List Spare) (bytes : List UInt8)
    (g : Nat → Word) (back : Word) : Prop :=
  ∀ v a, CallSite E.sp fs g back v →
    Loaded H S base start E mine k v.mem n old room last out cap
      (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] → Served p lib post v

/-- The words that the function saves. -/
private def Kept (m : Memory) (E : EvalCall) (g : Nat → Word) (back : Word) : Prop :=
  Slots m E.sp (pushSaved g E.guard back)

/-- The range of the saved words. -/
private def keptRange (E : EvalCall) : Word × Nat := (E.sp + 18446744073709551544#64, 72)

private theorem Kept.keeps (saved : Kept m E g back)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start fs E) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, Apart r (keptRange E)) : Kept heap E g back := by
  have area : ISA.Part (keptRange E) S := fixed.frame.slot _ _ (by decide)
  exact Slots.keeps saved keep (h.stage.work.owned (r := keptRange E) ⟨S, List.mem_cons_self, area⟩)
    (Clear.apart (r := keptRange E) gap) (by simp [pushSaved, keptRange])

private theorem Kept.changes (saved : Kept m E g back) (keep : Changes rs m heap)
    (gap : ∀ r ∈ rs, Apart r (keptRange E)) : Kept heap E g back :=
  Slots.changes saved keep (Clear.apart (r := keptRange E) gap) (by simp [pushSaved, keptRange])

/-- The slot for the new header is not in the function's frame. -/
private theorem placeKept
    (h : Loaded H S base start E mine k m n old room last out cap rows vs more)
    (fixed : EvalFixed p H lib S base start fs E) (some : rows.length < cap) :
    Apart (nextPlace out rows, 24) (keptRange E) :=
  (nextPlace_apart h.stage some).1.mono_right (fixed.frame.slot _ _ (by decide))

/-- The last instructions store both end pointers and return. -/
private theorem pushEnded (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Drafted H S base start E mine k m n old room last out cap rows vs (nextPlace out rows) t
      bytes)
    (some : rows.length < cap) (user : back.toNat < 2 ^ 47) (saved : Kept m E g back)
    (top : r 4 = E.sp + 18446744073709551520#64)
    (kept : ∀ j ∈ calleeSaved, r j =
      copyRegs g (nextPlace out rows) E.vec (word bytes.length) x j)
    (block : r 1 = t) (df : (⟨coreAMD64StackPushBase + 150, r, f, m, fs⟩ : State).directionFlag =
      false)
    (next : PushDone p H lib post S base start fs E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post ⟨coreAMD64StackPushBase + 150, r, f, m, fs⟩ := by
  obtain ⟨write, -, apart, readVec, writeVec⟩ := push_places fixed h.loaded.stage some
  have linked := helpers.work fixed.ses h.loaded.stage.work
  obtain ⟨-, v, path, pc, tls, top2, keep, f0, f16, f8, end_⟩ := pushDoneCopy (f := f) (fs := fs)
    linked kept block readVec writeVec h.loaded.stage.stack.last write apart.reads apart.symm.reads
  have h2 := h.push fixed some (keep.parts (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_self, vecField _⟩, List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩⟩)) f0 f16 f8 end_
  have saved2 := saved.changes keep (List.forall_mem_cons.mpr
    ⟨(placeKept h.loaded fixed some).mono (vecField _), List.forall_mem_singleton.mpr
      ((fixed.apart.mono (E.slot _ _ (by decide))).mono_right (vecEnd E)).symm⟩)
  refine .code path ?_
  have df2 := path.direction.trans df
  obtain ⟨pcW, r, f, mW, fsW⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, pc, top, kept, tls, mem⟩ := helperLeave (f := f) (r := r)
    (helpers.work fixed.ses h2.stage.work) (fixed.frame.room fixed.ses (by decide))
    (top2.trans top) user ((fixed.ses.canary h2.stage.work).trans fixed.guard) fixed.ses.tls saved2
  exact .code path (next w t ⟨pc, top, kept, tls, path.direction.trans df2⟩ (mem ▸ h2))

/-- The block is there, and the copy starts. -/
private theorem pushStarted (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs
      (scriptBlocks t bytes.length))
    (mem : ⟨slot, c, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (some : rows.length < cap) (user : back.toNat < 2 ^ 47) (saved : Kept m E g back)
    (top : r 4 = E.sp + 18446744073709551520#64)
    (kept : ∀ j ∈ calleeSaved, r j =
      copyRegs g (nextPlace out rows) E.vec (E.sp + slot) (word bytes.length) j)
    (block : r 1 = t) (null : bytes.length = 0 ↔ t = 0)
    (df : (⟨coreAMD64StackPushBase + 95, r, f, m, fs⟩ : State).directionFlag = false)
    (next : PushDone p H lib post S base start fs E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post ⟨coreAMD64StackPushBase + 95, r, f, m, fs⟩ := by
  have s : Source E out rows vs (E.sp + slot) c bytes := .inr ⟨_, mem, rfl, rfl, rfl⟩
  obtain ⟨write, away, -, -, -⟩ := push_places fixed h.stage some
  have fit := Spare.fit (h.slots _ mem)
  obtain ⟨begin_, end_, -, access⟩ := h.source fixed s short
  have mine_ (some : bytes.length ≠ 0) : (t, bytes.length) ∈ scriptBlocks t bytes.length := by
    simp [blocks_some some]
  have into (some : bytes.length ≠ 0) : UserSpan p.writable t bytes.length :=
    fixed.ses.writable h.stage.work (r := (t, bytes.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (mine_ some))))), .refl⟩ (by dsimp only; omega)
  obtain ⟨-, v, path, heap, keep, first, stop, rest⟩ := pushHoldCopy (f := f) (fs := fs)
    (helpers.work fixed.ses h.stage.work) (fixed.frame.room fixed.ses (by decide)) top kept block
    write (h.sourceHeader fixed s) (away.mono_right (E.slot slot 24 fit)).reads begin_ end_ short
    (fun some => by simpa using (access some).1.field 0 1 (by omega))
    (fun some => by simpa using (into some).field 0 1 (by omega))
  refine .code path ?_
  have dfV := path.direction.trans df
  have h1 := h.belowPlaced fixed some (keep.mono (by simp))
  have saved1 := saved.changes keep (List.forall_mem_singleton.mpr (placeKept h fixed some))
  have data := (h1.source fixed s short).2.2.1
  have blockKept (some : bytes.length ≠ 0) : Apart (t, bytes.length) (keptRange E) :=
    (h.stage.tempAway (List.mem_append_left _ (mine_ some))).mono_right
      (fixed.frame.slot _ _ (by decide))
  by_cases few : bytes.length ≤ 1
  · rw [ite_eq_left few] at rest
    obtain ⟨pc, top2, tls, kept2, r1, memV⟩ := rest
    obtain ⟨pcV, rV, fV, mV, fsV⟩ := v
    dsimp only at pc top2 tls kept2 r1 memV
    subst pc tls
    refine pushEnded helpers fixed ?_ some user ?_ (top2.trans top) kept2 r1 dfV next
    all_goals rw [memV]
    · by_cases none : bytes.length = 0
      · rw [ite_eq_left none]
        have nil := List.length_eq_zero_iff.mp none
        exact ⟨h1, first, stop, null, by simp [nil, ShaReply.argument, word], short⟩
      · rw [ite_eq_right none]
        have one : bytes.length = 1 := by omega
        have byte : Changes [(t, bytes.length)] heap (storeLE 1 heap t (readLE heap c 1)) := by
          simpa using Changes.store (rs := [(t, bytes.length)]) (off := 0) List.mem_cons_self
            (by omega) (by simp) heap (readLE heap c 1)
        have inside : ∀ r ∈ [(t, bytes.length)], ISA.Part r S ∨
            r ∈ scriptBlocks t bytes.length ++ vs.flatMap Spare.blocks := by simp [mine_ none]
        have keep0 := h1.stage.placeRead some byte inside 0#64 8 (by decide)
        have keep16 := h1.stage.placeRead some byte inside 16#64 8 (by decide)
        rw [BitVec.add_zero] at keep0
        refine ⟨?_, keep0.trans first, keep16.trans stop, null, copied_byte one data, short⟩
        rw [blocks_some none] at h1 ⊢
        exact h1.belowFill fixed (byte.mono (by simp))
    · by_cases none : bytes.length = 0
      · rw [ite_eq_left none]
        exact saved1
      · rw [ite_eq_right none]
        refine saved1.changes (rs := [(t, bytes.length)]) ?_
          (List.forall_mem_singleton.mpr (blockKept none))
        simpa using Changes.store (rs := [(t, bytes.length)]) (off := 0) List.mem_cons_self
          (by omega) (by simp) heap (readLE heap c 1)
  rw [ite_eq_right few] at rest
  obtain ⟨call, dst, from_, count⟩ := rest
  have none : bytes.length ≠ 0 := by omega
  have link : Changes (spots E.sp [(18446744073709551512#64, 8)]) heap v.mem := by
    rw [call.mem, linkSlot_eq, BitVec.add_assoc]
    exact storeLE_changes
  have low : Changes (spots E.sp lowSlots) heap v.mem := link.parts
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩)
  have h2 := h1.below fixed low
  have saved2 := saved1.changes link (spots_apart (zs := [(18446744073709551544#64, 72)])
    (by decide) · · _ (List.mem_singleton_self _))
  have data2 := (h2.source fixed s short).2.2.1
  obtain ⟨read, awayS⟩ := (h2.source fixed s short).2.2.2 none
  have at2 := h2
  rw [blocks_some none] at at2
  refine at2.copyBelow fixed call dfV (by decide) (by omega) dst from_ count read awayS
    fun z siteZ block' keepZ dataZ h3 => ?_
  have inside1 : ∀ r ∈ spots E.sp lowSlots, ISA.Part r S ∨
      r ∈ scriptBlocks t bytes.length ++ vs.flatMap Spare.blocks := fun r mem =>
    .inl ((E.slots low_fit r mem).trans fixed.frame.inside)
  have inside2 : ∀ r ∈ [(t, bytes.length), (E.sp + 18446744073709547416#64, 4096)],
      ISA.Part r S ∨ r ∈ scriptBlocks t bytes.length ++ vs.flatMap Spare.blocks :=
    List.forall_mem_cons.mpr ⟨.inr (List.mem_append_left _ (mine_ none)),
      List.forall_mem_singleton.mpr (.inl (fixed.frame.slot _ _ (by decide)))⟩
  have field (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE z.mem (nextPlace out rows + o) 8 = readLE heap (nextPlace out rows + o) 8 :=
    (h2.stage.placeRead some keepZ inside2 o 8 fit).trans
      (h1.stage.placeRead some low inside1 o 8 fit)
  have keep0 := field 0#64 (by decide)
  have keep16 := field 16#64 (by decide)
  rw [BitVec.add_zero] at keep0
  have saved3 := saved2.changes keepZ (List.forall_mem_cons.mpr ⟨blockKept none,
    List.forall_mem_singleton.mpr (SlotsApart.spots (r := (18446744073709547416#64, 4096))
      (s := (18446744073709551544#64, 72)) (by decide))⟩)
  have filled : Drafted H S base start E mine k z.mem n old room last out cap rows vs
      (nextPlace out rows) t bytes :=
    ⟨by rw [blocks_some none]; exact h3, keep0.trans first, keep16.trans stop, null,
      dataZ.trans data2, short⟩
  obtain ⟨pcZ, rZ, fZ, mZ, fsZ⟩ := z
  obtain ⟨pcE, topZ, keptZ, tlsZ, dfZ⟩ := siteZ
  dsimp only at *
  subst pcE tlsZ
  obtain ⟨-, y, pathY, pcY, tlsY, regsY, memY⟩ := pushBackCopy (f := fZ) (r := rZ) (fs := fsZ)
    (helpers.work fixed.ses h3.stage.work)
  refine .code pathY ?_
  have dfY := pathY.direction.trans dfZ
  obtain ⟨pcE, rY, fY, mY, fsY⟩ := y
  dsimp only at pcY tlsY regsY memY
  subst pcY tlsY regsY memY
  refine pushEnded (x := t + word bytes.length) helpers fixed filled some user saved3
    (by simpa [put_apply] using topZ)
    (fun j mem => ?_) (by simpa [put_apply] using block') dfY next
  refine Eq.trans ?_ (keptZ j mem)
  revert j
  simp [calleeSaved, put_apply]

/-- A call puts a copy of one of the vectors on top of the stack. -/
theorem Loaded.pushRoom (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs [])
    (mem : ⟨slot, c, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (call : Calling E.sp fs g m0 coreAMD64StackPushBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (dst : u.regs 7 = E.vec) (src : u.regs 6 = E.sp + slot)
    (some : rows.length < cap)
    (next : PushDone p H lib post S base start fs E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h.stage some
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  obtain ⟨pc, r, f, mU, fsU⟩ := u
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  obtain ⟨-, v, path, pc, tls, top1, three, five, twelve, six, rest, keep, saved⟩ := helperEnter
    (f := f) (guard := E.guard) (helpers.work fixed.ses h.stage.work) room' top linkAt
    ((fixed.ses.canary h.stage.work).trans fixed.guard) fixed.ses.tls (fixed.frame.guard fixed.ses)
    dst src readVec h.stage.stack.last h.stage.stack.stop (nextPlace_ne h.stage some) fixed.apart
  have savedG : Kept v.mem E g back := by
    have kept' := calleeSaved_all.mp kept
    simp only [Kept, pushSaved, ← kept'.1, ← kept'.2.1, ← kept'.2.2.1, ← kept'.2.2.2.1,
      ← kept'.2.2.2.2.1, ← kept'.2.2.2.2.2]
    exact saved
  have h1 := h.below fixed (keep.parts (spots_parts (by decide)))
  have rest' : ∀ j ∈ [14, 15], v.regs j = g j := fun j mem =>
    (rest j (List.mem_cons_of_mem _ mem)).trans
      (kept j ((by decide : ∀ j ∈ [14, 15], j ∈ calleeSaved) j mem))
  have df1 := path.direction.trans df
  refine .code path ?_
  have s : Source E out rows vs (E.sp + slot) c bytes := .inr ⟨_, mem, rfl, rfl, rfl⟩
  obtain ⟨begin_, end_, -, -⟩ := h1.source fixed s short
  have header := h1.sourceHeader fixed s
  obtain ⟨pc1, r1, f1, m1, fs1⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path2, heap, keep2, ask⟩ := pushAskCopy (f := f1) (fs := fs1)
    (helpers.work fixed.ses h1.stage.work) room' top1 three five twelve six rest' write header
    begin_ end_ short
  refine .code path2 ?_
  have df2 := path2.direction.trans df1
  have h2 := h1.belowPlaced fixed some (keep2.mono fun r mem =>
    List.mem_singleton.mp mem ▸ List.mem_cons_self)
  have saved2 := savedG.changes keep2 (List.forall_mem_singleton.mpr (placeKept h1 fixed some))
  by_cases none : bytes.length = 0
  · rw [ite_eq_left none] at ask
    obtain ⟨pc, top2, tls, kept2, block, memW⟩ := ask
    obtain ⟨pcW, rW, fW, mW, fsW⟩ := w
    dsimp only at pc top2 tls kept2 block memW
    subst pc tls memW
    refine pushStarted (t := 0) helpers fixed ?_ mem short some user saved2 (top2.trans top1) kept2
      block (by simp [none]) df2 next
    rw [none, scriptBlocks_none]
    exact h2.fewer
  · rw [ite_eq_right none] at ask
    obtain ⟨call2, count⟩ := ask
    have link : Changes (spots E.sp [(18446744073709551512#64, 8)]) heap w.mem := by
      rw [call2.mem, linkSlot_eq, BitVec.add_assoc]
      exact storeLE_changes
    have h3 := h2.below fixed (link.parts (List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_self, .offsets (by decide)⟩))
    have saved3 := saved2.changes link (spots_apart (zs := [(18446744073709551544#64, 72)])
      (by decide) · · _ (List.mem_singleton_self _))
    refine h3.createBelow fixed call2 df2 (by decide) count (by omega) (by unfold heapLimit; omega)
      fun z site nonnull keepZ h4 => ?_
    have saved4 := saved3.keeps h3 fixed keepZ (List.forall_mem_singleton.mpr
      (SlotsApart.spots (r := (18446744073709547416#64, 4096))
        (s := (18446744073709551544#64, 72)) (by decide)))
    obtain ⟨pcZ, rZ, fZ, mZ, fsZ⟩ := z
    obtain ⟨pcE, topZ, keptZ, tlsZ, dfZ⟩ := site
    dsimp only at *
    subst pcE tlsZ
    obtain ⟨-, y, pathY, pcY, tlsY, regsY, memY⟩ := pushGotCopy (f := fZ) (r := rZ) (fs := fsZ)
      (helpers.work fixed.ses h4.stage.work)
    refine .code pathY ?_
    have dfY := pathY.direction.trans dfZ
    obtain ⟨pcE, rY, fY, mY, fsY⟩ := y
    dsimp only at pcY tlsY regsY memY
    subst pcY tlsY regsY memY
    refine pushStarted (t := rZ 0) helpers fixed (by rw [blocks_some none]; exact h4) mem short some
      user saved4 (by simpa [put_apply] using topZ) (fun j mem => ?_) (by simp [put_apply])
      ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩ dfY next
    refine Eq.trans ?_ (keptZ j mem)
    revert j
    simp [calleeSaved, put_apply]

end BtcLean.Impl.ISA.X86.Interpreter
