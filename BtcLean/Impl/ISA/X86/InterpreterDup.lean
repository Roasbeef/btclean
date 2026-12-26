import BtcLean.Impl.ISA.X86.InterpreterDupCopy
import BtcLean.Impl.ISA.X86.InterpreterDupGrowCode

/-!
  # DUP on x86-64

  Checked claims:
  * `dupOpcode`: the handler reaches the end of an opcode with a second copy
    of the top element. It uses at most three requests.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out t b : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {row : StackRow} {g : Nat → Word} {u : State} {post : State → Prop}
  {stack : List (List UInt8)}

/-- The temporary vector is released, and the opcode ends. -/
private theorem dupRelease (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows [(t, c)])
    (call : Calling E.sp fs g m (HeapService.delete).base (evalEntry + 6909) u)
    (df : u.directionFlag = false) (block : u.regs 7 = t) (count : u.regs 6 = word c)
    (small : c ≤ 520) (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (items : stackItems rows = stack)
    (next : Going p H lib post S base start fs E mine k n stack) : Served p lib post u := by
  refine h.destroy fixed call df (by decide) block count (by omega) fun v site _ stage => ?_
  have linked := fixed.linked.work fixed.ses stage.work
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := site
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  obtain ⟨-, z, path, pcZ, tlsZ, regs, same⟩ := dupDone (r := rV) (f := fV) (fs := fsW) linked
  refine .code path (next z old room last out cap rows ⟨pcZ, regs ▸ topV,
    regs ▸ keptV.2.1.trans frame, regs ▸ keptV.2.2.1.trans script, tlsZ,
    path.direction.trans dfV⟩ items (same.symm ▸ stage))

/-- The copy goes to a full stack. -/
private theorem dupGrow (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1 + units (24 * grown rows.length)) u.mem n old room last
      out cap rows (scriptBlocks t bytes.length))
    (vector : ByteVector u.mem (E.sp + 736#64) t bytes.length bytes)
    (site : DupSite fs E (nextPlace out rows) (out + word (24 * cap)) bytes.length u)
    (full : rows.length = cap) (few : rows.length ≤ 4000256) (short : bytes.length ≤ 520)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df, size, zero, stop, full'⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, call, dst, pos, src⟩ := dupFull (n := bytes.length) (f := f) (fs := fsV)
    linked room' top frame (stop.trans (by rw [nextPlace, full])) full' vecAt
  have link := link_changes call
  have stage := h.changes fixed link (by decide) (by decide)
  have vector' := h.vectorSlots fixed vector (by decide) (fun b mem => mem)
    (.changes link (fixed.frame.owned h.work (by decide))) (by decide) (by decide)
  refine .code path (stage.grow fixed (stage.slotItem fixed vector' (by decide) (by decide)
    fun b mem => List.mem_append_right _ mem) call (path.direction.trans df) (by decide) dst
    (pos.trans (by rw [full])) src full few short fun v array a siteV keep stageV => ?_)
  have source := stage.slotItem fixed vector' (by decide) (by decide)
    fun b mem => List.mem_append_right _ mem
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have clear : Clear _ (E.sp + 736#64) 24 := Clear.apart (r := (E.sp + 736#64, 24))
    source.headerClear
  have first := (keep.read (source.headerOwned.head 8 (by decide))
    (by simpa using clear.field 0 8 (by decide))).trans vector'.first
  have hold := (keep.read (source.headerOwned.field 16 8 (by decide))
    (clear.field 16 8 (by decide))).trans vector'.stop
  rw [BitVec.add_assoc] at hold
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  obtain ⟨-, z, pathZ, rest⟩ := dupGrown (n := bytes.length) (r := rV) (f := fV) (fs := fsW)
    linkedV room' topV (keptV.2.1.trans frame) first hold vector.null
  have dfZ := pathZ.direction.trans dfV
  refine .code pathZ ?_
  by_cases none : bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcZ, tlsZ, topZ, frameZ, scriptZ, same⟩ := rest
    refine next z old room last array (grown rows.length) (rows ++ [⟨a, bytes.length, bytes⟩]) ⟨pcZ,
      topZ, frameZ.trans (keptV.2.1.trans frame),
      scriptZ.trans (keptV.2.2.1.trans script), tlsZ, dfZ⟩ stackItems_snoc ?_
    rw [same]
    simpa [scriptBlocks_none, none] using stageV
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨call', dst', count⟩ := rest
    rw [blocks_some none] at stageV
    exact dupRelease fixed (stageV.changes fixed (link_changes call') (by decide) (by decide))
      call' dfZ dst' count short (by simpa [put_apply] using keptV.2.1.trans frame)
      (by simpa [put_apply] using keptV.2.2.1.trans script) stackItems_snoc next

/-- Facts that every step of the body needs. -/
private theorem body_facts (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) :
    StackRoom p 65760 1856 0 E.sp ∧
      readLE m (E.sp + 160#64) 8 = E.vec ∧ Linked p m :=
  ⟨fixed.frame.room fixed.ses (by decide), h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells]),
    fixed.linked.work fixed.ses h.work⟩

/-- The copy of an empty element. -/
private theorem dupNothing (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      (scriptBlocks t bytes.length))
    (vector : ByteVector u.mem (E.sp + 736#64) t bytes.length bytes)
    (site : DupSite fs E (nextPlace out rows) (out + word (24 * cap)) bytes.length u)
    (some : rows.length < cap) (none : bytes.length = 0)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  obtain ⟨room', vecAt, linked⟩ := body_facts fixed h
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have null := vector.null.mp none
  have begin_ := vector.first.trans null
  have end_ := vector.last
  rw [none, null, BitVec.add_assoc] at end_
  have differ := nextPlace_ne h some
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df, size, zero, stop, full⟩ := site
  simp only [dupTest, none, ↓reduceIte] at pcE zero size
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, pcW, tlsW, topW, frameW, scriptW, keep, first, last', stop', end'⟩ :=
    dupEmpty (f := f) (fs := fsV) linked room' top frame size (zero trivial) stop full differ write
      away apart vecAt readVec writeVec h.stack.last begin_ end_
  have nil := List.length_eq_zero_iff.mp none
  subst nil
  refine .code path (next w old room last out cap (rows ++ [⟨0, 0, []⟩]) ⟨pcW, topW,
    frameW.trans frame, scriptW.trans script, tlsW, path.direction.trans df⟩ stackItems_snoc
    (Stage.publish (b := 0) (c := 0) (os := []) fixed ?_ some keep (by simp) (by simp)
      (h.skipKept fixed some (os := []) keep (by simp)) first
      (by simpa [word] using last') stop' rfl (by simp) (by simp)
      (by simp [ShaReply.argument, word]) end'))
  simpa [scriptBlocks_none, none] using h

/-- The new element is finished, and the temporary vector is released. -/
private theorem dupEnd (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      [(b, bytes.length), (t, bytes.length)])
    (vector : ByteVector u.mem (E.sp + 736#64) t bytes.length bytes)
    (site : EvalSite fs E (evalEntry + 8621) u) (some : rows.length < cap)
    (at_ : u.regs 3 = nextPlace out rows) (from_ : u.regs 13 = t)
    (end_ : u.regs 1 = b + word bytes.length) (pos : bytes.length ≠ 0) (nonnull : b ≠ 0)
    (short : bytes.length ≤ 520) (first : readLE u.mem (nextPlace out rows) 8 = b)
    (stop : readLE u.mem (nextPlace out rows + 16#64) 8 = b + word bytes.length)
    (data : ShaReply.argument u.mem b (word bytes.length) = bytes)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  obtain ⟨room', vecAt, linked⟩ := body_facts fixed h
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have hold := vector.stop
  rw [BitVec.add_assoc] at hold
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, first', last', stop', end', call, dst, count⟩ :=
    dupPublish (f := f) (fs := fsV) linked room' top frame at_ end_ from_ vecAt readVec writeVec
      h.stack.last write away fixed.apart apart hold
  have stage : Stage H S base start E mine k heap n old room last out cap
      (rows ++ [⟨b, bytes.length, bytes⟩]) [(t, bytes.length)] := by
    refine Stage.publish (os := [(56#64, 8)]) fixed ?_ some keep (by decide) (by decide)
      (h.skipKept fixed some keep (by decide)) (first'.trans first) last' (stop'.trans stop) rfl
      ⟨fun eq => absurd eq pos, fun eq => absurd eq nonnull⟩ short data end'
    rw [blocks_some pos]
    exact h
  exact .code path (dupRelease fixed (stage.changes fixed (link_changes call) (by decide)
    (by decide)) call (path.direction.trans df) dst count short frame script stackItems_snoc next)

/-- The new block gets the contents of the temporary vector. -/
private theorem dupFill (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      [(u.regs 0, bytes.length), (t, bytes.length)])
    (vector : ByteVector u.mem (E.sp + 736#64) t bytes.length bytes)
    (site : CallSite E.sp fs g (evalEntry + 8551) u) (at_ : g 3 = nextPlace out rows)
    (size : g 14 = word bytes.length) (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (some : rows.length < cap) (pos : bytes.length ≠ 0) (nonnull : u.regs 0 ≠ 0)
    (short : bytes.length ≤ 520)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  obtain ⟨room', vecAt, linked⟩ := body_facts fixed h
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have span (q : Word × Nat) (mem : q ∈ [(u.regs 0, bytes.length), (t, bytes.length)]) :
      ∃ b ∈ S :: (stageBlocks old room out cap rows [(u.regs 0, bytes.length),
        (t, bytes.length)] ++ mine), Part q b :=
    ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ mem))), .refl⟩
  have source : UserSpan p.readable t bytes.length := fixed.ses.readable h.work
    (r := (t, bytes.length)) (span _ (by simp)) (by dsimp only; omega)
  have target : UserSpan p.writable (u.regs 0) bytes.length := fixed.ses.writable h.work
    (r := (u.regs 0, bytes.length)) (span _ (by simp)) (by dsimp only; omega)
  have own : ∀ b ∈ scriptBlocks t bytes.length, b ∈ [(u.regs 0, bytes.length),
      (t, bytes.length)] := by simp [blocks_some pos]
  have gap (b : Word × Nat) (mem : b ∈ scriptBlocks t bytes.length) :
      Apart (u.regs 0, bytes.length) b := by
    rw [blocks_some pos] at mem
    obtain rfl := List.mem_singleton.mp mem
    have := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp
      h.work.apart).1).2.1).2.1
    exact (List.pairwise_cons.mp this).1 _ (List.mem_singleton_self _)
  have end_ := vector.last
  rw [BitVec.add_assoc] at end_
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  rw [calleeSaved_all] at kept
  obtain ⟨-, w, path, heap, keep, first, stop, rest⟩ := dupStore (b := r 0) (f := f) (fs := fsV)
    linked room' top (kept.2.1.trans frame) (kept.1.trans at_) (kept.2.2.2.2.1.trans size) rfl
    write away.reads vector.first end_ (by omega) short
    (by simpa using source.field 0 1 (by omega)) (by simpa using target.field 0 1 (by omega))
  refine .code path ?_
  have dfW := path.direction.trans df
  have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
  have owned : ∀ q ∈ [(nextPlace out rows, 24)], H.Owned m q.1 q.2 := by
    obtain ⟨mem, part, -⟩ := nextPlace_inside h some
    exact List.forall_mem_singleton.mpr (h.work.owned (r := (nextPlace out rows, 24))
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩)
  have vector1 := h.vectorPush (os := []) fixed vector (by decide) own some
    (.changes keep owned) (by simp [pushRanges]) (by simp) (by simp)
  by_cases one : bytes.length = 1
  · simp only [one, ↓reduceIte] at rest
    obtain ⟨pcW, tlsW, topW, keptW, r1, same⟩ := rest
    rw [calleeSaved_all] at keptW
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptW
    have byte : Changes ((r 0, bytes.length) :: spots E.sp []) heap w.mem := by
      rw [same]
      exact .store (off := 0) List.mem_cons_self (by omega) (by simp) _ _
    have parts : ∀ q ∈ (r 0, bytes.length) :: spots E.sp [],
        Part q S ∨ q ∈ [(r 0, bytes.length), (t, bytes.length)] := by simp [spots]
    have keep0 := staged.placeRead some byte parts 0#64 8 (by decide)
    have keep16 := staged.placeRead some byte parts 16#64 8 (by decide)
    rw [BitVec.add_zero] at keep0
    have vector2 := staged.vectorFill (os := []) fixed vector1 (by decide) own (r := (r 0,
      bytes.length)) (by simp) gap (.changes byte (List.forall_mem_cons.mpr
        ⟨staged.tempOwned (r := (r 0, bytes.length)) (by simp), by simp [spots]⟩))
      (fun q mem => mem) (by simp) (by simp)
    refine dupEnd fixed (staged.fill fixed byte (by simp) (by simp)) vector2 ⟨pcW, topW,
      keptW.2.1.trans (kept.2.1.trans frame), keptW.2.2.1.trans (kept.2.2.1.trans script), tlsW,
      dfW⟩ some (keptW.1.trans (kept.1.trans at_)) keptW.2.2.2.1 (by rw [r1, one]) pos nonnull
      short (keep0.trans first) (keep16.trans stop) ?_ next
    rw [same]
    exact copied_byte one vector1.data
  simp only [one, ↓reduceIte] at rest
  obtain ⟨call, dst, from_, count⟩ := rest
  have link := link_changes call
  have stage := staged.changes fixed link (by decide) (by decide)
  have vector2 := staged.vectorSlots fixed vector1 (by decide) own
    (.changes link (fixed.frame.owned staged.work (by decide))) (by decide) (by decide)
  have linkParts : ∀ q ∈ spots E.sp [(18446744073709551608#64, 8)],
      Part q S ∨ q ∈ [(r 0, bytes.length), (t, bytes.length)] := fun q mem => .inl
    (fixed.frame.slots (os := [(18446744073709551608#64, 8)]) (by decide) q mem)
  refine stage.copy fixed call dfW (by decide) (by omega) dst from_ count source
    (h.tempAway (r := (t, bytes.length)) (by simp)).symm fun v siteV block keepV dataV stageV => ?_
  have parts : ∀ q ∈ (r 0, bytes.length) :: spots E.sp [(18446744073709547512#64, 4096)],
      Part q S ∨ q ∈ [(r 0, bytes.length), (t, bytes.length)] := List.forall_mem_cons.mpr
    ⟨.inr List.mem_cons_self, fun q mem => .inl
      (fixed.frame.slots (os := [(18446744073709547512#64, 4096)]) (by decide) q mem)⟩
  have field (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE v.mem (nextPlace out rows + o) 8 = readLE heap (nextPlace out rows + o) 8 :=
    (stage.placeRead some keepV parts o 8 fit).trans (staged.placeRead some link linkParts o 8 fit)
  have keep0 := field 0#64 (by decide)
  have keep16 := field 16#64 (by decide)
  rw [BitVec.add_zero] at keep0
  have vector3 := stage.vectorFill (os := [(18446744073709547512#64, 4096)]) fixed vector2
    (by decide) own (r := (r 0, bytes.length)) (by simp) gap
    (.changes keepV (List.forall_mem_cons.mpr
      ⟨stage.tempOwned (r := (r 0, bytes.length)) (by simp),
        fixed.frame.owned (os := [(18446744073709547512#64, 4096)]) stage.work (by decide)⟩))
    (fun q mem => mem) (by decide) (by decide)
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have whole := dataV.trans vector2.data
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, r1, keptZ, same⟩ :=
    dupCopied (r := rV) (f := fV) (fs := fsW) linkedV
  refine .code pathZ (dupEnd fixed (same.symm ▸ stageV) (same.symm ▸ vector3) ⟨pcZ,
    (keptZ 4 (by decide)).trans topV,
    (keptZ 5 (by decide)).trans (keptV.2.1.trans (kept.2.1.trans frame)),
    (keptZ 12 (by decide)).trans (keptV.2.2.1.trans (kept.2.2.1.trans script)), tlsZ,
    pathZ.direction.trans dfV⟩ some ((keptZ 3 (by decide)).trans (keptV.1.trans (kept.1.trans at_)))
    ((keptZ 13 (by decide)).trans keptV.2.2.2.1)
    (by rw [r1, block, keptV.2.2.2.2.1, kept.2.2.2.2.1, size]) pos nonnull short
    (by rw [same]; exact keep0.trans first) (by rw [same]; exact keep16.trans stop)
    (by rw [same]; exact whole) next)

/-- The copy goes to a stack with room. -/
private theorem dupPlace (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows
      [(t, bytes.length)])
    (vector : ByteVector u.mem (E.sp + 736#64) t bytes.length bytes)
    (site : DupSite fs E (nextPlace out rows) (out + word (24 * cap)) bytes.length u)
    (some : rows.length < cap) (pos : bytes.length ≠ 0) (short : bytes.length ≤ 520)
    (next : Going p H lib post S base start fs E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  obtain ⟨room', vecAt, linked⟩ := body_facts fixed h
  obtain ⟨write, away, apart, readVec, writeVec⟩ := push_places fixed h some
  have differ := nextPlace_ne h some
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df, size, zero, stop, full⟩ := site
  simp only [dupTest, pos, ↓reduceIte] at pcE
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, call, count⟩ := dupRoom (f := f) (fs := fsV) linked room' top
    frame size stop full differ write
  have own : ∀ b ∈ scriptBlocks t bytes.length, b ∈ [(t, bytes.length)] := by
    simp [blocks_some pos]
  have all : Changes ((nextPlace out rows, 24) :: spots E.sp [(18446744073709551608#64, 8)]) m
      w.mem := keep.wider.trans (link_changes call).behind
  have stage := h.placed fixed some all (by decide) (by decide)
  have parts : ∀ q ∈ (nextPlace out rows, 24) :: spots E.sp [(18446744073709551608#64, 8)],
      ∃ b ∈ S :: (stageBlocks old room out cap rows [(t, bytes.length)] ++ mine), Part q b := by
    obtain ⟨mem, part, -⟩ := nextPlace_inside h some
    exact List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩,
      List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.frame.slot _ 8 (by decide)⟩⟩
  have vector1 := h.vectorPush (os := [(18446744073709551608#64, 8)]) fixed vector (by decide) own
    some (.changes all fun q mem => h.work.owned (parts q mem))
    (List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun q mem =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)⟩) (by decide) (by decide)
  refine .code path (stage.create fixed call (path.direction.trans df) (by decide) count (by omega)
    (by unfold heapLimit; omega) fun v siteV nonnull keepV stageV => ?_)
  have vector2 := stage.vectorSlots (os := [(18446744073709547512#64, 4096)]) fixed vector1
    (by decide) own keepV (by decide) (by decide)
  have own' : ∀ b ∈ scriptBlocks t bytes.length, b ∈ [(v.regs 0, bytes.length),
      (t, bytes.length)] := by simp [blocks_some pos]
  exact dupFill fixed stageV vector2 siteV (by simpa [put_apply] using stop)
    (by simpa [put_apply] using size) (by simpa [put_apply] using frame)
    (by simpa [put_apply] using script) some pos nonnull short next

/-- The DUP handler from its first instruction to the end of the opcode. -/
theorem dupOpcode (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1 + growth (rows ++ [row]).length cap + 1) u.mem n old
      room last out cap (rows ++ [row]) [])
    (few : (rows ++ [row]).length ≤ 4000256) (site : EvalSite fs E (evalEntry + 6656) u)
    (next : Going p H lib post S base start fs E mine k n
      (row.bytes :: stackItems (rows ++ [row]))) : Served p lib post u := by
  have short := h.short row (by simp)
  refine dupCopy fixed h site fun v t siteV vector stage => ?_
  by_cases full : (rows ++ [row]).length = cap
  · rw [growth_full full.ge] at stage
    exact dupGrow fixed stage vector siteV full few short next
  have some := lt_of_le_of_ne stage.stack.fits full
  by_cases none : row.bytes.length = 0
  · exact dupNothing fixed stage.fewer.fewer vector siteV some none next
  · rw [blocks_some none] at stage
    exact dupPlace fixed stage.fewer vector siteV some none short next

end BtcLean.Impl.ISA.X86.Interpreter
