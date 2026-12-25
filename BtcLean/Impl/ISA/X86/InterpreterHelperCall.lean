import BtcLean.Impl.ISA.X86.InterpreterHelperPush
import BtcLean.Impl.ISA.X86.InterpreterHelperRange
import BtcLean.Impl.ISA.X86.InterpreterAnswer
import BtcLean.Impl.ISA.X86.InterpreterVerify

/-!
  # Calls to the stack helpers on x86-64

  A handler removes the top element, pushes an answer or checks an index by
  a call. Its own temporary blocks may stay in use.

  Checked claims:
  * After the call the stack of the interpreter has one element less, one
    element more, or the same elements.
  * No call changes a slot of the frame above the stack pointer.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.Interpreter (encodeBool)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out back o : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n i j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow} {g : Nat → Word} {u : State} {post : State → Prop}
  {bit : Bool}

/-- The part of the stack that the helpers and the storage functions use. -/
def helperSlots : List (Word × Nat) :=
  [(18446744073709551608#64, 8), (18446744073709547512#64, 4096), (18446744073709551576#64, 32),
    (18446744073709551592#64, 8), (18446744073709551544#64, 8), (18446744073709551560#64, 48),
    (18446744073709551512#64, 8), (18446744073709547416#64, 4096)]

/-- A slot of the frame that no helper changes. -/
def Above (o : Word) (i : Nat) : Prop :=
  (o + 65760#64).toNat + i ≤ 67616 ∧ ∀ z ∈ helperSlots, SlotsApart z (o, i)

instance (o : Word) (i : Nat) : Decidable (Above o i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Changes to the listed slots do not reach it. -/
theorem Above.clear (h : Above o i) (sub : ∀ z ∈ os, z ∈ helperSlots) :
    Clear (spots E.sp os) (E.sp + o) i :=
  Clear.apart (r := (E.sp + o, i)) (List.forall_mem_map.mpr fun z mem => (h.2 z (sub z mem)).spots)

/-- The top element is removed by a call. -/
theorem Stage.popAbove (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row]) temp)
    (call : Calling E.sp fs g m coreAMD64PopStackBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (at_ : u.regs 7 = E.vec)
    (next : ∀ v, CallSite E.sp fs g back v →
      (∀ o i, Above o i → readLE v.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Stage H S base start E mine k v.mem n old room last out cap rows temp → Served p lib post v) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨header, end_, few, source, away, short⟩ := h.top fixed
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  have quiet (o : Word) (i : Nat) (above : Above o i) : Quiet popSlots o i := by
    refine ⟨above.1, fun z mem => above.2 z ?_⟩
    exact (by decide : ∀ z ∈ (18446744073709551608#64, 8) :: (18446744073709547512#64, 4096) ::
      popSlots, z ∈ helperSlots) z mem
  refine h.popped (os := popSlots) (g := g) (back := back) (Q := CallSite E.sp fs g back) fixed df
    user (by decide) (by decide) ?_ (fun t _ site keep stage => next t site
      (fun o i above => keep o i (quiet o i above)) stage)
    fun v site keep stage => next v site (fun o i above => keep o i (quiet o i above)) stage
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, mem, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  obtain ⟨valid, t, path, keep, ended, tls, kept', rest⟩ := popBody (f := f) (fs := fs0)
    (back := back) (guard := E.guard) linked room' top at_ user linkAt
    ((fixed.ses.canary h.work).trans fixed.guard)
    fixed.ses.tls (fixed.frame.guard fixed.ses) readVec writeVec fixed.apart away
    (fixed.ses.away.mono fixed.inside).reads h.stack.first end_ rfl few source
    (h.topVec fixed) header.first header.stop
  refine ⟨valid, t, path, t.mem, keep, ended, ?_⟩
  have kept2 (j : Nat) (mem : j ∈ calleeSaved) := (kept' j mem).trans (kept j mem)
  by_cases none : row.ptr = 0
  · rw [ite_eq_left none] at rest ⊢
    exact ⟨⟨rest.1, rest.2, kept2, tls, path.direction.trans df⟩, rfl⟩
  · rw [ite_eq_right none] at rest ⊢
    have linkT := (keep.read (Clear.apart (r := (E.sp + 18446744073709551608#64, 8))
      (List.forall_mem_cons.mpr ⟨((fixed.apart.mono (E.slot 18446744073709551608#64 8
        (by decide))).mono_right (vecEnd E)).symm, List.forall_mem_singleton.mpr
          (SlotsApart.spots (r := (18446744073709551576#64, 32))
            (s := (18446744073709551608#64, 8)) (by decide))⟩))).trans linkAt
    rw [← linkSlot_eq] at linkT
    exact ⟨⟨rest.1, tls, (same_store linkT).symm, rest.2.1.trans (linkSlot_eq _).symm, kept2⟩,
      rest.2.2⟩

/-- A good index passes the check. -/
theorem Stage.rangeCall (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m coreAMD64StackRangeBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (first : u.regs 7 = out)
    (last_ : u.regs 6 = out + word (24 * rows.length)) (index : u.regs 2 = word i)
    (lt : i < rows.length)
    (next : ∀ v, CallSite E.sp fs g back v →
      (∀ o i, Above o i → readLE v.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Stage H S base start E mine k v.mem n old room last out cap rows temp → Served p lib post v) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linkAt := call.link
  have small := le_trans h.stack.fits h.stack.small
  rw [call.top, linkSlot_eq] at linkAt
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, mem, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  obtain ⟨-, t, path, pc, top', kept', tls, keep⟩ := rangeBody (f := f) (guard := E.guard)
    (helpers.work fixed.ses h.work) room' top user linkAt
    ((fixed.ses.canary h.work).trans fixed.guard) fixed.ses.tls (fixed.frame.guard fixed.ses) first
    last_ index lt (by omega)
  exact .code path (next t ⟨pc, top', fun j mem => (kept' j mem).trans (kept j mem), tls,
    path.direction.trans df⟩ (fun o i above => keep.read (above.clear (by decide)))
    (h.changes fixed keep (by decide) (by decide)))

/-- The push of an answer gets its block from a call further down the stack. -/
private theorem Stage.createBelow (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (call : Calling (E.sp + 18446744073709551520#64) fs g m (HeapService.new).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47) (count : u.regs 7 = word j)
    (pos : 0 < j) (limit : j ≤ heapLimit)
    (next : ∀ v, CallSite (E.sp + 18446744073709551520#64) fs g back v → v.regs 0 ≠ 0 →
      H.Keeps (spots E.sp [(18446744073709547416#64, 4096)]) u.mem v.mem →
      Stage H S base start E mine k v.mem n old room last out cap rows ((v.regs 0, j) :: temp) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨news, trail, own⟩ := h.trail
  have inner : StackFrame S 4112 96 (E.sp + 18446744073709551520#64) :=
    fixed.frame.callee (inner := E.sp + 18446744073709551520#64) (taken := 96) (low := 4112)
      (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm) (by decide) (by decide) (by decide)
  have range : [callRange (E.sp + 18446744073709551520#64)] =
      spots E.sp [(18446744073709547416#64, 4096)] := by
    simp only [callRange, spots, List.map_cons, List.map_nil, BitVec.add_assoc, BitVec.reduceAdd]
  have scratch : ∃ r ∈ E.ranges, Part (callRange (E.sp + 18446744073709551520#64)) r := by
    refine ⟨E.range, List.mem_cons_self, ?_⟩
    rw [callRange, BitVec.add_assoc]
    exact E.slot _ _ (by decide)
  refine createBlock fixed.ses inner (by decide) (by decide) call df user h.work trail scratch count
    pos limit fun v site some keep work trail => next v site some (range ▸ keep) ?_
  rw [range] at keep
  have away := h.away (fixed.frame.slot 18446744073709547416#64 4096 (by decide))
  refine h.after fixed keep (spots_apart (by decide))
    (List.forall_mem_singleton.mpr (fixed.apart.mono (E.slot _ _ (by decide))))
    (List.forall_mem_singleton.mpr away.1)
    (List.forall_mem_singleton.mpr fun b mem => away.2 b (mem_stageBlocks mem))
    (work.perm ?_) ⟨_, trail, fun b mem => ?_⟩
  · have := List.perm_middle (a := (v.regs 0, j)) (l₁ := scriptBlocks old room ++
      stackBlocks out cap rows) (l₂ := temp ++ mine)
    simpa only [stageBlocks, List.append_assoc, List.cons_append] using this.symm
  · simp only [stageBlocks, List.mem_append, List.mem_cons] at mem own ⊢
    rcases mem with mem | mem | mem | mem
    · exact .inr (own b (.inl mem))
    · exact .inr (own b (.inr (.inl mem)))
    · exact .inl mem
    · exact .inr (own b (.inr (.inr mem)))

/-- An answer is pushed by a call. -/
theorem Stage.pushCall (helpers : StackHelpers p base) (answers : Answers p H S base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows temp)
    (some : rows.length < cap)
    (call : Calling E.sp fs g m coreAMD64StackPushBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (at_ : u.regs 7 = E.vec) (from_ : u.regs 6 = answerAt bit)
    (next : ∀ v ptr, CallSite E.sp fs g back v →
      (∀ o i, Above o i → readLE v.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Stage H S base start E mine k v.mem n old room last out cap
        (rows ++ [⟨ptr, answerSize bit, encodeBool bit⟩]) temp → Served p lib post v) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  obtain ⟨a, static⟩ := answers bit
  have gap := h.placeStatic some static
  have outer := (nextPlace_apart h some).1
  have linkAt := call.link
  rw [call.top, linkSlot_eq] at linkAt
  have savedFit (g : Nat → Word) (a b : Word) : ∀ v ∈ pushSaved g a b,
      (v.1 - 18446744073709551544#64).toNat + 8 ≤ 72 := by
    simp [pushSaved]
  have area : ISA.Part (E.sp + 18446744073709551544#64, 72) S := fixed.frame.slot _ _ (by decide)
  have vecArea : Apart (E.vec + 8#64, 8) (E.sp + 18446744073709551544#64, 72) :=
    ((fixed.apart.mono (E.slot _ _ (by decide))).mono_right (vecEnd E)).symm
  have aboveIn (o : Word) (i : Nat) (above : Above o i) : ISA.Part (E.sp + o, i) S :=
    fixed.frame.slot o i above.1
  have aboveVec (o : Word) (i : Nat) (above : Above o i) : Apart (E.vec + 8#64, 8) (E.sp + o, i) :=
    ((fixed.apart.mono (E.slot o i above.1)).mono_right (vecEnd E)).symm
  -- the epilogue
  have leave : ∀ (w : State) (ptr : Word), w.pc = coreAMD64StackPushBase + 162 → w.fsBase = fs →
      w.regs 4 = E.sp + 18446744073709551520#64 → w.directionFlag = false →
      Slots w.mem E.sp (pushSaved g E.guard back) →
      (∀ o i, Above o i → readLE w.mem (E.sp + o) i = readLE u.mem (E.sp + o) i) →
      Stage H S base start E mine k w.mem n old room last out cap
        (rows ++ [⟨ptr, answerSize bit, encodeBool bit⟩]) temp → Served p lib post w := by
    intro w ptr pc tls top df saved same stage
    obtain ⟨pcW, r, f, m0, fsW⟩ := w
    dsimp only at *
    subst pc tls
    obtain ⟨-, t, path, pc, top, kept, tls, mem⟩ := helperLeave (f := f) (r := r)
      (helpers.work fixed.ses stage.work) room' top user
      ((fixed.ses.canary stage.work).trans fixed.guard) fixed.ses.tls saved
    exact .code path (next t ptr ⟨pc, top, kept, tls, path.direction.trans df⟩ (mem ▸ same)
      (mem ▸ stage))
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, mem, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  obtain ⟨-, t, path, pc, tls, top1, three, five, twelve, six, -, keep, saved⟩ := helperEnter
    (f := f) (guard := E.guard) (helpers.work fixed.ses h.work) room' top linkAt
    ((fixed.ses.canary h.work).trans fixed.guard) fixed.ses.tls (fixed.frame.guard fixed.ses) at_
    from_ readVec h.stack.last h.stack.stop (nextPlace_ne h some) fixed.apart
  have savedG : Slots t.mem E.sp (pushSaved g E.guard back) := by
    have kept' := calleeSaved_all.mp kept
    simp only [pushSaved, ← kept'.1, ← kept'.2.1, ← kept'.2.2.1, ← kept'.2.2.2.1, ← kept'.2.2.2.2.1,
      ← kept'.2.2.2.2.2]
    exact saved
  have stage1 := h.changes fixed keep (by decide) (by decide)
  have same1 (o : Word) (i : Nat) (above : Above o i) := keep.read (above.clear (by decide))
  have df1 := path.direction.trans df
  have now := static.now stage1.work
  have first := now.first
  have end_ := now.last
  rw [answer_length] at end_
  refine .code path ?_
  obtain ⟨pc1, r1, f1, m1, fs1⟩ := t
  dsimp only at *
  subst pc tls
  cases bit
  · obtain ⟨-, w, path2, pc, tls, top2, keep2, z0, z8, z16, ended⟩ := helperEmpty (f := f1)
      (helpers.work fixed.ses stage1.work) room' three five twelve six readVec writeVec
      stage1.stack.last write apart static.read gap first
      (end_.trans (by simp [answerSize, word]))
    have stage2 := (stage1.fewer (j := 1)).answeredFalse fixed some keep2 z0 z8 z16 ended
    refine .code path2 (leave w 0 pc tls (top2.trans top1) (path2.direction.trans df1)
      (savedG.changes keep2 (Clear.apart (r := (E.sp + 18446744073709551544#64, 72))
        (List.forall_mem_cons.mpr ⟨outer.mono_right area, List.forall_mem_singleton.mpr vecArea⟩))
        (savedFit _ _ _)) (fun o i above => ?_) stage2)
    exact (keep2.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr
      ⟨outer.mono_right (aboveIn o i above), List.forall_mem_singleton.mpr
        (aboveVec o i above)⟩))).trans (same1 o i above)
  · obtain ⟨-, w, path2, heap, keep2, call2, count⟩ := helperRequest (f := f1) (fs := fs1)
      (helpers.work fixed.ses stage1.work) room' top1 three five twelve six write static.read first
      end_
    have df2 := path2.direction.trans df1
    have link : Changes (spots E.sp [(18446744073709551512#64, 8)]) heap w.mem := by
      rw [call2.mem, linkSlot_eq, BitVec.add_assoc]
      exact storeLE_changes
    have stage2 := stage1.placed (os := []) fixed some keep2 (by simp) (by simp)
    have stage3 := stage2.changes fixed link (by decide) (by decide)
    refine .code path2 (stage3.createBelow fixed call2 df2 (by decide) count (by decide) (by decide)
      fun v site nonnull keepV stage4 => ?_)
    have now4 := static.now stage4.work
    have end4 := now4.last
    rw [answer_length] at end4
    have own : ((v.regs 0, 1) : Word × Nat) ∈ (v.regs 0, 1) :: temp := List.mem_cons_self
    have awayB := stage4.tempAway own
    have into : UserSpan p.writable (v.regs 0) 1 := fixed.ses.writable stage4.work
      (r := (v.regs 0, 1)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
        (by simp [stageBlocks])), .refl⟩ (show 1 < 2 ^ 47 by decide)
    have linked4 := helpers.work fixed.ses stage4.work
    have df4 := site.direction
    have kept4 := calleeSaved_all.mp site.kept
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept4
    have last4 := stage4.stack.last
    obtain ⟨pc4, r4, f4, m4, fs4⟩ := v
    obtain ⟨pcE, top4, -, tls4, -⟩ := site
    dsimp only at *
    subst pcE tls4
    obtain ⟨-, x, path5, heap5, keep5, first5, stop5, more, pc5, tls5, top5, end5, ended5⟩ :=
      helperStore (f := f4) linked4 room' rfl kept4.1 kept4.2.1 kept4.2.2.1 kept4.2.2.2.1 readVec
        writeVec last4 write apart into static.read gap now4.first end4 static.readBytes
        (awayB.mono_right fixed.inside)
    have stage5 := stage4.answeredTrue fixed some nonnull static keep5 first5 stop5 more end5 ended5
    have same (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616)
        (far : SlotsApart (18446744073709551512#64, 8) (o, i))
        (far' : SlotsApart (18446744073709547416#64, 4096) (o, i)) :
        readLE x.mem (E.sp + o) i = readLE m1 (E.sp + o) i := by
      have inS : ISA.Part (E.sp + o, i) S := fixed.frame.slot o i fit
      have vecGap : Apart (E.vec + 8#64, 8) (E.sp + o, i) :=
        ((fixed.apart.mono (E.slot o i fit)).mono_right (vecEnd E)).symm
      have one {r : Word × Nat} (away : Apart r (E.sp + o, i)) : Clear [r] (E.sp + o) i :=
        Clear.apart (r := (E.sp + o, i)) (List.forall_mem_singleton.mpr away)
      have place := outer.mono_right inS
      refine (more.read (Clear.apart (r := (E.sp + o, i)) (List.forall_mem_cons.mpr
        ⟨place.mono (vecField _), List.forall_mem_singleton.mpr vecGap⟩))).trans ?_
      refine ((show Changes [(r4 0, 1)] heap5 _ from storeLE_changes).read
        (one (awayB.mono_right inS))).trans ?_
      refine (keep5.read (one place)).trans ?_
      refine (keepV.read (stage3.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self, inS⟩)
        (one far'.spots)).trans ?_
      exact (link.read (one far.spots)).trans (keep2.read (one place))
    refine .code path5 (leave x _ pc5 tls5 (top5.trans top4) (path5.direction.trans df4)
      (fun v mem => ?_) (fun o i above => (same o i above.1 (above.2 _ (by decide))
        (above.2 _ (by decide))).trans (same1 o i above)) stage5)
    have fit : ∀ v ∈ pushSaved g E.guard back, (v.1 + 65760#64).toNat + 8 ≤ 67616 ∧
        SlotsApart (18446744073709551512#64, 8) (v.1, 8) ∧
        SlotsApart (18446744073709547416#64, 4096) (v.1, 8) := by
      simp only [pushSaved, List.forall_mem_cons]
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, List.forall_mem_nil _⟩
    exact (same v.1 8 (fit v mem).1 (fit v mem).2.1 (fit v mem).2.2).trans (savedG v mem)

end BtcLean.Impl.ISA.X86.Interpreter
