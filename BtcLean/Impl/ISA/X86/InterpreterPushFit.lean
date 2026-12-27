import BtcLean.Impl.ISA.X86.InterpreterPushCode
import BtcLean.Impl.ISA.X86.InterpreterRows

/-!
  # A push onto a script stack with room on x86-64

  The outer block has room for one more header. The payload vector stays as
  it is, and the new element is a copy of its contents.

  Checked claims:
  * The handler reaches the size check with the payload on the stack.
  * It uses at most one request.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out b : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap c : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u v : State} {post : State → Prop}

/-- What the size check needs: RDX holds the number of elements. -/
def Checking (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ v old room last out cap rows, EvalSite fs E (evalEntry + 684) v →
    v.regs 13 = E.altLast → v.regs 15 = E.altFirst → v.regs 2 = word rows.length →
    stackItems rows = stack →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- The ranges of the two objects outside the frame. -/
theorem push_places (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) :
    UserSpan p.writable (nextPlace out rows) 24 ∧ Apart (nextPlace out rows, 24) E.range ∧
      Apart (nextPlace out rows, 24) (E.vec, 24) ∧ UserSpan p.readable E.vec 24 ∧
      UserSpan p.writable E.vec 24 := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  obtain ⟨outer, -⟩ := nextPlace_apart h some
  exact ⟨fixed.ses.writable h.work (r := (nextPlace out rows, 24))
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩ (by decide : 24 < 2 ^ 47),
    outer.mono_right fixed.frame.inside, outer.mono_right fixed.inside,
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47),
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)⟩

/-- The element has been copied. Its header still lacks the end pointer. -/
theorem pushFinish (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k v.mem n old room last out cap rows (scriptBlocks b c))
    (some : rows.length < cap) (few : rows.length ≤ 8000511)
    (site : EvalSite fs E (evalEntry + 1887) v)
    (at_ : v.regs 3 = nextPlace out rows) (size : v.regs 13 = word last.length)
    (block : v.regs 1 = b) (first : readLE v.mem (nextPlace out rows) 8 = b)
    (stop : readLE v.mem (nextPlace out rows + 16#64) 8 = b + word c)
    (exact_ : c = last.length) (null : c = 0 ↔ b = 0) (short : last.length ≤ 520)
    (data : ShaReply.argument v.mem b (word last.length) = last)
    (run : E.closed = 4294967295#64)
    (next : Checking p H lib post S base start fs E mine k n (last :: stackItems rows)) :
    Served p lib post v := by
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE v.mem (E.sp + o) i = w := h.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells])
  have alt := cell 320#64 8 E.altFirst (by simp [EvalCall.cells])
  have altEnd := cell 328#64 8 E.altLast (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m, fsV⟩ := v
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, scriptT, r13, r15, r2, keep, start_, end_,
    stop_, top', cond⟩ :=
    pushPublish (f := f) (fs := fsV) linked room' top frame at_ size block vecAt readVec
      writeVec h.stack.last h.stack.first rfl few write away fixed.apart apart alt altEnd
  refine .code path ?_
  have below : ∀ o ∈ [((112#64 : Word), 8)], (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by decide
  have whole : ShaReply.argument t.mem b (word last.length) = last := by
    refine Eq.trans ?_ data
    by_cases none : c = 0
    · have : last.length = 0 := exact_ ▸ none
      simp [this, ShaReply.argument, word]
    have mem : (b, c) ∈ scriptBlocks b c := by simp [blocks_some none]
    have mem' : (b, c) ∈ stageBlocks old room out cap rows (scriptBlocks b c) := by
      simp [stageBlocks, mem]
    have away' := h.work.away _ (List.mem_append_left _ mem')
    refine keep.argument ?_
    rw [Counts.value (by omega), ← exact_]
    refine Clear.apart (r := (b, c)) (List.forall_mem_cons.mpr
      ⟨(nextPlace_apart h some).2 _ (by simp [mem]), List.forall_mem_cons.mpr
        ⟨(away'.mono_right ((vecEnd E).trans fixed.inside)).symm, fun r mem => ?_⟩⟩)
    exact (away'.mono_right ((E.slots below r mem).trans fixed.frame.inside)).symm
  have stage : Stage H S base start E mine k t.mem n old room last out cap
      (rows ++ [⟨b, c, last⟩]) [] := by
    refine Stage.push (row := ⟨b, c, last⟩) (os := [(112#64, 8)]) fixed
      ((List.append_nil (scriptBlocks b c)).symm ▸ h) some keep (by decide) below
      (cond.trans run.symm)
      ⟨start_.trans first, end_, stop_.trans stop, exact_.ge, by dsimp only; omega,
        null, whole⟩ ?_ short
    rw [top', nextPlace, BitVec.add_assoc]
    exact congrArg (out + ·) (Counts.add (24 * rows.length) 24)
  refine next t old room last out cap _ ⟨pcT, topT, frameT.trans frame, scriptT.trans script,
    tlsT, path.direction.trans df⟩ r13 r15 (by simpa using r2) stackItems_snoc stage

/-- The next header is not the end of the outer block. -/
theorem nextPlace_ne (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) : nextPlace out rows ≠ out + word (24 * cap) := by
  have := h.stack.small
  intro eq
  have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp eq)
  rw [Counts.value (by omega), Counts.value (by omega)] at this
  omega

/-- The payload is copied to its own block. -/
private theorem pushBytes (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k v.mem n old room last out cap rows
      [(v.regs 0, last.length)])
    (some : rows.length < cap) (few : rows.length ≤ 8000511)
    (site : CallSite E.sp fs g (evalEntry + 1824) v)
    (at_ : g 3 = nextPlace out rows) (size : g 13 = word last.length)
    (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (nonnull : v.regs 0 ≠ 0) (pos : last.length ≠ 0) (short : last.length ≤ 520)
    (run : E.closed = 4294967295#64)
    (next : Checking p H lib post S base start fs E mine k n (last :: stackItems rows)) :
    Served p lib post v := by
  obtain ⟨write, away, apart, -, -⟩ := push_places fixed h some
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have begin_ := h.payload.first
  have end_ := h.payload.last
  rw [BitVec.add_assoc] at end_
  have count := h.payload.count
  obtain ⟨b, own, part⟩ := h.payload.inside (List.length_pos_iff.mp (by omega))
  have blockMem : b ∈ stageBlocks old room out cap rows [(v.regs 0, last.length)] ++ mine :=
    List.mem_append_left _ (List.mem_append_left _ own)
  have newMem : (v.regs 0, last.length) ∈
      stageBlocks old room out cap rows [(v.regs 0, last.length)] ++ mine :=
    List.mem_append_left _ (by simp [stageBlocks])
  have source : UserSpan p.readable old last.length := fixed.ses.readable h.work
    (r := (old, last.length)) ⟨b, List.mem_cons_of_mem _ blockMem, part⟩ (by dsimp only; omega)
  have target : UserSpan p.writable (v.regs 0) last.length := fixed.ses.writable h.work
    (r := (v.regs 0, last.length)) ⟨_, List.mem_cons_of_mem _ newMem, .refl⟩
    (by dsimp only; omega)
  have outer : Apart S (old, last.length) := ((h.work.away b blockMem).mono part).symm
  have null : last.length = 0 ↔ v.regs 0 = 0 :=
    ⟨fun eq => absurd eq pos, fun eq => absurd eq nonnull⟩
  have low : ∀ o ∈ [((18446744073709551608#64 : Word), 8)], ∀ z ∈ stageSlots, SlotsApart o z := by
    decide
  obtain ⟨pc, r, f, m, fsV⟩ := v
  obtain ⟨pcE, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  rw [calleeSaved_all] at kept
  obtain ⟨-, t, path, heap, keep, first, stop, rest⟩ := pushStore (f := f) (fs := fsV) (b := r 0)
    linked room' top (kept.2.1.trans frame) (kept.1.trans at_) (kept.2.2.2.1.trans size) rfl write
    away.reads begin_ end_ (by omega) short (by simpa using source.field 0 1 (by omega))
    (by simpa using target.field 0 1 (by omega))
  refine .code path ?_
  have dfT := path.direction.trans df
  have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
  by_cases one : last.length = 1
  · simp only [one, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, topT, keptT, block, same⟩ := rest
    rw [calleeSaved_all] at keptT
    simp only [pushing, put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptT
    have byte : Changes ((r 0, last.length) :: spots E.sp []) heap t.mem := by
      rw [same]
      exact .store (off := 0) List.mem_cons_self (by omega) (by simp) _ _
    have stage := staged.fill fixed byte (by simp) (by simp)
    have parts : ∀ q ∈ (r 0, last.length) :: spots E.sp [],
        Part q S ∨ q ∈ [(r 0, last.length)] := by simp [spots]
    have keep0 := staged.placeRead some byte parts 0#64 8 (by decide)
    have keep16 := staged.placeRead some byte parts 16#64 8 (by decide)
    rw [BitVec.add_zero] at keep0
    refine pushFinish fixed (by rwa [blocks_some pos]) some few
      ⟨pcT, topT, keptT.2.1.trans (kept.2.1.trans frame),
        keptT.2.2.1.trans (kept.2.2.1.trans script), tlsT, dfT⟩ keptT.1
      (keptT.2.2.2.1.trans (by rw [one])) block (keep0.trans first) (keep16.trans (one ▸ stop)) rfl
      null short ?_ run next
    refine Eq.trans (slice_congr (by omega) fun i lt => ?_) staged.payload.data
    obtain rfl : i = 0 := by omega
    rw [same]
    simp [storeLE, readLE, word]
  · simp only [one, ↓reduceIte] at rest
    obtain ⟨call, dst, from_, count'⟩ := rest
    have stage : Stage H S base start E mine k t.mem n old room last out cap rows
        [(r 0, last.length)] := by
      refine Stage.placed (os := [(18446744073709551608#64, 8)]) fixed h some ?_ low (by decide)
      exact keep.wider.trans (link_changes call).behind
    refine stage.copy fixed call dfT (by decide) (by omega) dst from_ count' source outer
      fun w siteW block keepW dataW stageW => ?_
    have linkedW := fixed.linked.work fixed.ses stageW.work
    have parts : ∀ q ∈ (r 0, last.length) :: spots E.sp [(18446744073709547512#64, 4096)],
        Part q S ∨ q ∈ [(r 0, last.length)] := List.forall_mem_cons.mpr
      ⟨.inr (List.mem_singleton_self _), fun q mem => .inl
        (fixed.frame.slots (os := [(18446744073709547512#64, 4096)]) (by decide) q mem)⟩
    have link : Changes (spots E.sp [(18446744073709551608#64, 8)]) heap t.mem :=
      link_changes call
    have linkParts : ∀ q ∈ spots E.sp [(18446744073709551608#64, 8)],
        Part q S ∨ q ∈ [(r 0, last.length)] := fun q mem => .inl
      (fixed.frame.slots (os := [(18446744073709551608#64, 8)]) (by decide) q mem)
    have field (o : Word) (fit : o.toNat + 8 ≤ 24) :
        readLE w.mem (nextPlace out rows + o) 8 = readLE heap (nextPlace out rows + o) 8 :=
      (stage.placeRead some keepW parts o 8 fit).trans
        (staged.placeRead some link linkParts o 8 fit)
    have keep0 := field 0#64 (by decide)
    rw [BitVec.add_zero] at keep0
    have keep16 := field 16#64 (by decide)
    have value := dataW.trans stage.payload.data
    obtain ⟨pcW, rW, fW, mW, fsW⟩ := w
    obtain ⟨pcE, topW, keptW, tlsW, dfW⟩ := siteW
    dsimp only at *
    subst pcE tlsW
    rw [calleeSaved_all] at keptW
    simp only [pushing, put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptW
    obtain ⟨-, z, pathZ, pcZ, tlsZ, blockZ, keptZ, same⟩ := pushCopied (f := fW) (r := rW)
      (fs := fsW) linkedW
    refine .code pathZ (pushFinish fixed (by rw [same, blocks_some pos]; exact stageW) some few
      ⟨pcZ, (keptZ 4 (by decide)).trans topW, (keptZ 5 (by decide)).trans
        (keptW.2.1.trans (kept.2.1.trans frame)), (keptZ 12 (by decide)).trans
        (keptW.2.2.1.trans (kept.2.2.1.trans script)), tlsZ, pathZ.direction.trans dfW⟩
      ((keptZ 3 (by decide)).trans keptW.1) ((keptZ 13 (by decide)).trans keptW.2.2.2.1)
      (blockZ.trans block) (by rw [same]; exact keep0.trans first)
      (by rw [same]; exact keep16.trans stop) rfl null short (by rw [same]; exact value)
      run next)

/-- A push with room for one more header. -/
theorem pushFit (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows [])
    (some : rows.length < cap) (few : rows.length ≤ 8000511)
    (site : EvalSite fs E (evalEntry + 1754) u) (short : last.length ≤ 520)
    (run : E.closed = 4294967295#64)
    (next : Checking p H lib post S base start fs E mine k n (last :: stackItems rows)) :
    Served p lib post u := by
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE u.mem (E.sp + o) i = w := h.cells _ mem
  have vecAt := cell 160#64 8 E.vec (by simp [EvalCall.cells])
  have begin_ := h.payload.first
  have end_ := h.payload.last
  rw [BitVec.add_assoc] at end_
  have differ := nextPlace_ne h some
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, keep, rest⟩ := pushEnter (f := f) (fs := fsV) linked room' top frame
    vecAt readVec h.stack.last h.stack.stop differ write away.reads begin_ end_ short
  refine .code path ?_
  have dfT := path.direction.trans df
  by_cases none : last.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp none
    simp only [List.length_nil, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, topT, keptT, block, same, first, stop⟩ := rest
    rw [calleeSaved_all] at keptT
    simp only [pushing, put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptT
    refine pushFinish (b := 0) (c := 0) (last := []) fixed (Stage.placed (os := []) fixed h.fewer
      some (same.symm ▸ keep) (by simp) (by simp)) some few
      ⟨pcT, topT, keptT.2.1.trans frame, keptT.2.2.1.trans script, tlsT, dfT⟩ keptT.1 keptT.2.2.2.1
      block first stop rfl (by simp) short (by simp [ShaReply.argument, word])
      run next
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨call, count⟩ := rest
    have stage : Stage H S base start E mine (k + 1) t.mem n old room last out cap rows [] := by
      refine Stage.placed (os := [(18446744073709551608#64, 8)]) fixed h some ?_ (by decide)
        (by decide)
      exact keep.wider.trans (link_changes call).behind
    refine stage.create fixed call dfT (by decide) count (by omega) (by unfold heapLimit; omega)
      fun v siteV nonnull _ stage => ?_
    exact pushBytes fixed stage some few siteV (by simp [pushing, put_apply, nextPlace])
      (by simp [pushing, put_apply]) (by simpa [pushing, put_apply] using frame)
      (by simpa [pushing, put_apply] using script) nonnull none short run next

end BtcLean.Impl.ISA.X86.Interpreter
