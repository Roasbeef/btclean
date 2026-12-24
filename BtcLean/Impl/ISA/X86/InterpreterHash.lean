import BtcLean.Impl.ISA.X86.InterpreterDigest
import BtcLean.Impl.ISA.X86.InterpreterDrop
import BtcLean.Impl.ISA.X86.InterpreterHashPushCode

/-!
  # HASH160 on x86-64

  Checked claims:
  * `hashOpcode`: the handler reaches the end of an opcode with the HASH160
    of the top element in its place. It uses at most two requests.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out b t : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {row : StackRow} {u : State} {post : State → Prop}
  {stack : List (List UInt8)}

/-- The copy is finished, and the result is released. -/
private theorem hashEnd (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [(t, 20), (b, 20)])
    (vector : ByteVector u.mem (E.sp + 960#64) b 20 bytes) (len : bytes.length = 20)
    (site : EvalSite fs E (evalEntry + 3032) u) (some : rows.length < cap)
    (at_ : u.regs 3 = nextPlace out rows) (from_ : u.regs 13 = b) (size : u.regs 14 = 20#64)
    (block : u.regs 0 = t) (nonnull : t ≠ 0) (first : readLE u.mem (nextPlace out rows) 8 = t)
    (stop : readLE u.mem (nextPlace out rows + 16#64) 8 = t + word 20)
    (data : ShaReply.argument u.mem t (word 20) = bytes) (items : stackItems rows = stack)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stack)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have hold := vector.stop
  rw [BitVec.add_assoc] at hold
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, first', last', stop', end', call, dst, count⟩ :=
    hashPublish (f := f) (fs := fsV) linked room' top frame at_ block from_ size vecAt readVec
      writeVec h.stack.last write away fixed.apart apart hold
  have stage : Stage H S base start E mine k heap n old room last out cap
      (rows ++ [⟨t, 20, bytes⟩]) [(b, 20)] := by
    refine Stage.publish (os := [(56#64, 8)]) fixed ?_ some keep (by decide) (by decide)
      (h.skipKept fixed some keep (by decide)) (first'.trans first) (by rw [len]; exact last')
      (stop'.trans stop) len.symm ⟨fun eq => absurd eq (by decide), fun eq => absurd eq nonnull⟩
      (by omega) (by rw [len]; exact data) end'
    exact h
  have dfW := path.direction.trans df
  refine .code path ((stage.changes fixed (link_changes call) (by decide) (by decide)).destroy fixed
    call dfW (by decide) dst count (by decide) fun v siteV _ stageV => ?_)
  have linkedV := fixed.linked.work fixed.ses stageV.work
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, same⟩ := hashDone (r := rV) (f := fV) (fs := fsW) linkedV
  exact .code pathZ (next z old room last out cap _ ⟨pcZ, regs ▸ topV,
    regs ▸ keptV.2.1.trans frame, regs ▸ keptV.2.2.1.trans script, tlsZ,
    pathZ.direction.trans dfV⟩ (by rw [stackItems_snoc, items]) (same.symm ▸ stageV))

/-- Two temporary blocks do not overlap. -/
private theorem temps_apart {q r : Word × Nat}
    (h : Stage H S base start E mine k m n old room last out cap rows [q, r]) : Apart q r :=
  (List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp h.work.apart).1).2.1).2.1).1 _ (List.mem_singleton_self _)

/-- The new block gets the contents of the result. -/
private theorem hashCopy {g : Nat → Word} (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      [(u.regs 0, 20), (b, 20)])
    (vector : ByteVector u.mem (E.sp + 960#64) b 20 bytes) (len : bytes.length = 20)
    (site : CallSite E.sp fs g (evalEntry + 2969) u) (some : rows.length < cap)
    (at_ : g 3 = nextPlace out rows) (size : g 13 = 20#64) (frame : g 5 = E.sp + 1840#64)
    (script : g 12 = E.script) (nonnull : u.regs 0 ≠ 0) (items : stackItems rows = stack)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stack)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have source : UserSpan p.readable b 20 := fixed.ses.readable h.work (r := (b, 20))
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [stageBlocks])), .refl⟩
    (show 20 < 2 ^ 47 by decide)
  have own : ∀ q ∈ scriptBlocks b 20, q ∈ [(u.regs 0, 20), (b, 20)] := by simp [scriptBlocks]
  have gap : ∀ q ∈ scriptBlocks b 20, Apart (u.regs 0, 20) q := by
    rw [blocks_some (by decide)]
    exact List.forall_mem_singleton.mpr (temps_apart h)
  have end_ := vector.last
  rw [len, BitVec.add_assoc] at end_
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  rw [calleeSaved_all] at kept
  obtain ⟨-, w, path, heap, keep, first, stop, call, dst, from_, count⟩ :=
    hashStore (f := f) (fs := fsV) linked room' top (kept.2.1.trans frame) (kept.1.trans at_)
      (kept.2.2.2.1.trans size) rfl write away.reads vector.first end_
  have dfW := path.direction.trans df
  have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
  have owned : ∀ q ∈ [(nextPlace out rows, 24)], H.Owned m q.1 q.2 := by
    obtain ⟨mem, part, -⟩ := nextPlace_inside h some
    exact List.forall_mem_singleton.mpr (h.work.owned (r := (nextPlace out rows, 24))
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩)
  have vector1 := h.vectorPush (os := []) fixed vector (by decide) own some
    (.changes keep owned) (by simp [pushRanges]) (by simp) (by simp)
  have link := link_changes call
  have stage := staged.changes fixed link (by decide) (by decide)
  have vector2 := staged.vectorSlots fixed vector1 (by decide) own
    (.changes link (fixed.frame.owned staged.work (by decide))) (by decide) (by decide)
  have linkParts : ∀ q ∈ spots E.sp [(18446744073709551608#64, 8)],
      Part q S ∨ q ∈ [(r 0, 20), (b, 20)] := fun q mem => .inl
    (fixed.frame.slots (os := [(18446744073709551608#64, 8)]) (by decide) q mem)
  refine .code path (stage.copy fixed call dfW (by decide) (by decide) dst from_ count source
    (h.tempAway (r := (b, 20)) (by simp)).symm fun v siteV block keepV dataV stageV => ?_)
  have parts : ∀ q ∈ (r 0, 20) :: spots E.sp [(18446744073709547512#64, 4096)],
      Part q S ∨ q ∈ [(r 0, 20), (b, 20)] := List.forall_mem_cons.mpr
    ⟨.inr List.mem_cons_self, fun q mem => .inl
      (fixed.frame.slots (os := [(18446744073709547512#64, 4096)]) (by decide) q mem)⟩
  have field (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE v.mem (nextPlace out rows + o) 8 = readLE heap (nextPlace out rows + o) 8 :=
    (stage.placeRead some keepV parts o 8 fit).trans (staged.placeRead some link linkParts o 8 fit)
  have keep0 := field 0#64 (by decide)
  have keep16 := field 16#64 (by decide)
  rw [BitVec.add_zero] at keep0
  have vector3 := stage.vectorFill (os := [(18446744073709547512#64, 4096)]) fixed vector2
    (by decide) own (r := (r 0, 20)) (by simp) gap
    (.changes keepV (List.forall_mem_cons.mpr
      ⟨stage.tempOwned (r := (r 0, 20)) (by simp),
        fixed.frame.owned (os := [(18446744073709547512#64, 4096)]) stage.work (by decide)⟩))
    (fun q mem => mem) (by decide) (by decide)
  have whole := vector2.data
  rw [len] at whole
  have keptV := siteV.kept
  rw [calleeSaved_all] at keptV
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  exact hashEnd fixed stageV vector3 len ⟨siteV.pc, siteV.top,
    keptV.2.1.trans (kept.2.1.trans frame), keptV.2.2.1.trans (kept.2.2.1.trans script),
    siteV.tls, siteV.direction⟩ some (keptV.1.trans (kept.1.trans at_)) keptV.2.2.2.1
    keptV.2.2.2.2.1 block nonnull (keep0.trans first) (keep16.trans stop) (dataV.trans whole)
    items next

/-- The result gets a second block. -/
private theorem hashPlace (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows [(b, 20)])
    (vector : ByteVector u.mem (E.sp + 960#64) b 20 bytes) (len : bytes.length = 20)
    (site : EvalSite fs E (evalEntry + 2903) u) (some : rows.length < cap)
    (at_ : u.regs 3 = nextPlace out rows) (items : stackItems rows = stack)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stack)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have differ := nextPlace_ne h some
  have end_ := vector.last
  rw [len, BitVec.add_assoc] at end_
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, call, count⟩ := hashRoom (f := f) (fs := fsV) linked room' top
    frame at_ vecAt readVec h.stack.stop differ vector.first end_ write
  have own : ∀ q ∈ scriptBlocks b 20, q ∈ [((b : Word), 20)] := by simp [scriptBlocks]
  have all : Changes ((nextPlace out rows, 24) :: spots E.sp [(18446744073709551608#64, 8)]) m
      w.mem := keep.wider.trans (link_changes call).behind
  have stage := h.placed fixed some all (by decide) (by decide)
  have parts : ∀ q ∈ (nextPlace out rows, 24) :: spots E.sp [(18446744073709551608#64, 8)],
      ∃ c ∈ S :: (stageBlocks old room out cap rows [(b, 20)] ++ mine), Part q c := by
    obtain ⟨mem, part, -⟩ := nextPlace_inside h some
    exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩,
      List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.frame.slot _ 8 (by decide)⟩⟩
  have vector1 := h.vectorPush (os := [(18446744073709551608#64, 8)]) fixed vector (by decide) own
    some (.changes all fun q mem => h.work.owned (parts q mem))
    (List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun q mem =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)⟩) (by decide) (by decide)
  refine .code path (stage.create fixed call (path.direction.trans df) (by decide) count
    (by decide) (by decide) fun v siteV nonnull keepV stageV => ?_)
  have vector2 := stage.vectorSlots (os := [(18446744073709547512#64, 4096)]) fixed vector1
    (by decide) own keepV (by decide) (by decide)
  exact hashCopy fixed stageV vector2 len siteV some (by simpa [put_apply] using at_)
    (by simp [put_apply]) (by simpa [put_apply] using frame) (by simpa [put_apply] using script)
    nonnull items next

/-- The top element is removed. -/
private theorem hashRelease (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap (rows ++ [row])
      [(b, 20)])
    (vector : ByteVector u.mem (E.sp + 960#64) b 20 bytes) (len : bytes.length = 20)
    (site : EvalSite fs E (evalEntry + 9658) u)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  have writeVec : UserSpan p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside (by decide : 24 < 2 ^ 47)
  have some : rows.length < cap := by
    have := h.stack.fits
    simp at this
    omega
  obtain ⟨header, end_, few, source, away, short⟩ := h.top fixed
  have apart := h.topVec fixed
  have stop_ := header.stop
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, ended, rest⟩ := hashPop (f := f) (fs := fsV) linked room' top
    frame vecAt readVec writeVec h.stack.first end_ rfl few source apart header.first stop_
  have dfW := path.direction.trans df
  have dropped := h.drop (os := []) fixed keep (by simp) (by simp) ended
  have own (q : Word × Nat) (mem : q ∈ scriptBlocks b 20) : q = (b, 20) := by
    simpa [scriptBlocks] using mem
  have slot := E.slot 960#64 24 (by decide)
  have vector1 : ByteVector heap (E.sp + 960#64) b 20 bytes :=
    h.vector fixed vector (by decide) (by simp [scriptBlocks])
      (.changes keep (List.forall_mem_singleton.mpr
        (h.work.owned (r := (E.vec + 8#64, 8)) ⟨S, List.mem_cons_self,
          (vecEnd E).trans fixed.inside⟩)))
      (List.forall_mem_singleton.mpr ((fixed.apart.mono slot).mono_right (vecEnd E)).symm)
      (List.forall_mem_singleton.mpr fun q mem => own q mem ▸
        ((h.tempAway (r := (b, 20)) (by simp)).mono_right ((vecEnd E).trans fixed.inside)).symm)
  refine .code path ?_
  by_cases none : row.ptr = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcW, tlsW, topW, keptW, same⟩ := rest
    rw [calleeSaved_all] at keptW
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptW
    have empty : row.blocks = [] := by
      rw [StackRow.blocks, header.null.mpr none, scriptBlocks_none]
    rw [empty, List.nil_append, ← same] at dropped
    rw [← same] at vector1
    exact hashPlace fixed dropped vector1 len ⟨pcW, topW, keptW.2.1.trans frame,
      keptW.2.2.1.trans script, tlsW, dfW⟩ some keptW.1 rfl next
  · rw [ite_eq_right none] at rest
    obtain ⟨call, dst, count⟩ := rest
    have big : row.cap ≠ 0 := fun eq => none (header.null.mp eq)
    rw [StackRow.blocks, blocks_some big, List.singleton_append] at dropped
    have link := link_changes call
    have stage := dropped.changes fixed link (by decide) (by decide)
    have vector2 := dropped.vectorSlots fixed vector1 (by decide) (by simp [scriptBlocks])
      (.changes link (fixed.frame.owned dropped.work (by decide))) (by decide) (by decide)
    refine stage.destroy fixed call dfW (by decide) dst count
      (lt_of_le_of_lt header.small (by decide)) fun v siteV keepV stageV => ?_
    have gap := temps_apart stage
    have vector3 : ByteVector v.mem (E.sp + 960#64) b 20 bytes :=
      stage.vector fixed vector2 (by decide) (by simp [scriptBlocks]) keepV
        (List.forall_mem_cons.mpr ⟨(stage.tempAway (r := (row.ptr, row.cap)) (by simp)).mono_right
          (slot.trans fixed.frame.inside), List.forall_mem_singleton.mpr
            (SlotsApart.spots (r := (18446744073709547512#64, 4096)) (s := (960#64, 24))
              (by decide))⟩)
        (List.forall_mem_cons.mpr ⟨fun q mem => own q mem ▸ gap, List.forall_mem_singleton.mpr
          fun q mem => own q mem ▸ ((stage.tempAway (r := (b, 20)) (by simp)).mono_right
            (fixed.frame.slot 18446744073709547512#64 4096 (by decide))).symm⟩)
    have linkedV := fixed.linked.work fixed.ses stageV.work
    have lastV := stageV.stack.last
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
    obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
    dsimp only at *
    subst pcE tlsV
    rw [calleeSaved_all] at keptV
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
    obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, r3, same⟩ := hashPopped (r := rV) (f := fV) (fs := fsW)
      linkedV keptV.2.2.2.2.1 readVec lastV
    exact .code pathZ (hashPlace fixed (same.symm ▸ stageV) (same.symm ▸ vector3) len ⟨pcZ,
      (regs 4 (by decide)).trans topV, (regs 5 (by decide)).trans (keptV.2.1.trans frame),
      (regs 12 (by decide)).trans (keptV.2.2.1.trans script), tlsZ, pathZ.direction.trans dfV⟩
      some r3 rfl next)

/-- The HASH160 handler from its first instruction to the end of the opcode. -/
theorem hashOpcode (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 2564) u) (code : u.regs 6 = word 0xa9)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word 0xa9)
    (next : Going p H lib post S base start fs E mine k n
      (Hash160.hash160 row.bytes :: stackItems rows)) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h.work
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨header, end_, few, source, away, short⟩ := h.top fixed
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, call, count⟩ := hashEnter (f := f) (fs := fsV) linked room' top
    frame code vecAt readVec h.stack.first end_ rfl few
  have staged := h.changes fixed keep (by decide) (by decide)
  have link := link_changes call
  have stage := staged.changes fixed link (by decide) (by decide)
  refine .code path (stage.create fixed call (path.direction.trans df) (by decide) count
    (by decide) (by decide) fun v siteV nonnull keepV stageV => ?_)
  have slotKept {o : Word} {j : Nat} (sep : SlotsApart (o, j) (180#64, 4)) :
      ∀ q ∈ spots E.sp [(o, j)], Apart q (E.sp + 180#64, 4) :=
    List.forall_mem_singleton.mpr sep.spots
  have opcodeV : readLE v.mem (E.sp + 180#64) 4 = word 0xa9 := by
    refine (keepV.read (stage.work.owned (r := (E.sp + 180#64, 4)) ⟨S, List.mem_cons_self,
      fixed.frame.slot 180#64 4 (by decide)⟩) (Clear.apart (r := (E.sp + 180#64, 4))
        (slotKept (o := 18446744073709547512#64) (j := 4096) (by decide)))).trans ?_
    refine (link.read (Clear.apart (r := (E.sp + 180#64, 4)) (slotKept (by decide)))).trans ?_
    exact (keep.read (Clear.apart (r := (E.sp + 180#64, 4)) (slotKept (by decide)))).trans opcode
  have vecV : readLE v.mem (E.sp + 160#64) 8 = E.vec :=
    stageV.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have write : UserSpan p.writable (v.regs 0) 20 := fixed.ses.writable stageV.work
    (r := (v.regs 0, 20)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
      (by simp [stageBlocks])), .refl⟩ (show 20 < 2 ^ 47 by decide)
  have awayV : Apart (v.regs 0, 20) (E.sp - BitVec.ofNat 64 65760, 67616) :=
    (stageV.tempAway (r := (v.regs 0, 20)) (by simp)).mono_right fixed.frame.inside
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, topZ, frameZ, scriptZ, headZ, keepZ, first, last', stop⟩ :=
    hashClear (r := rV) (f := fV) (fs := fsW) linkedV room' topV (keptV.2.1.trans frame)
      keptV.2.2.2.2.1 keptV.1 rfl vecV opcodeV write awayV
  have len : (ShaReply.argument z.mem (rV 0) (word 20)).length = 20 := by
    simp [ShaReply.argument, word]
  refine .code pathZ (hashDigest sha cover fixed (b := rV 0)
    (bytes := ShaReply.argument z.mem (rV 0) (word 20))
    ⟨stageV.fill fixed keepZ (by decide) (by decide), ⟨first, ?_, ?_, len.le, by decide,
      ⟨fun eq => absurd eq (by decide), fun eq => absurd eq nonnull⟩, by rw [len]⟩, len⟩
    ⟨pcZ, topZ.trans rfl, frameZ.trans (keptV.2.1.trans frame),
      scriptZ.trans (keptV.2.2.1.trans script), tlsZ, pathZ.direction.trans dfV⟩
    (headZ.trans keptV.2.2.2.1) fun x siteX done => ?_)
  · rw [len, BitVec.add_assoc]
    exact last'
  · rw [BitVec.add_assoc]
    exact stop
  · exact hashRelease fixed done.1 done.2.1 done.2.2 siteX next

end BtcLean.Impl.ISA.X86.Interpreter
