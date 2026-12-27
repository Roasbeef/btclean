import BtcLean.Impl.ISA.X86.InterpreterDupCopy
import BtcLean.Impl.ISA.X86.InterpreterFromAltCode
import BtcLean.Impl.ISA.X86.InterpreterFromAltCopyCode
import BtcLean.Impl.ISA.X86.InterpreterSideItem

/-!
  # The push of OP_FROMALTSTACK on x86-64

  Checked claims:
  * `fromAltPush`: the handler reaches the code that shortens the alternative
    stack with a copy of its top element on the main stack. It uses at most
    two requests.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out item ptr b : Word} {E : EvalCall}
  {mine side : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}
  {stack : List (List UInt8)}

/-- What follows the push. The registers hold both ends of the alternative
stack. -/
def Pulled (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (stack : List (List UInt8)) : Prop :=
  ∀ v old room last out cap rows, EvalSite fs E (evalEntry + 4691) v → v.regs 1 = E.altLast →
    v.regs 15 = E.altFirst → stackItems rows = stack →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- The registers while the copy is made. -/
structure PullSite (fs : Word) (E : EvalCall) (pc place : Word) (v : State) : Prop where
  /-- The registers of the loop. -/
  site : EvalSite fs E pc v
  /-- The end of the alternative stack. -/
  altLast : v.regs 1 = E.altLast
  /-- The start of the alternative stack. -/
  altFirst : v.regs 15 = E.altFirst
  /-- The new header. -/
  place : v.regs 3 = place

/-- The contents are in place, and the push is finished. -/
private theorem pullEnd (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      (scriptBlocks b bytes.length)) (some : rows.length < cap)
    (site : PullSite fs E (evalEntry + 4672) (nextPlace out rows) u) (block : u.regs 7 = b)
    (size : u.regs 13 = word bytes.length) (null : bytes.length = 0 ↔ b = 0)
    (short : bytes.length ≤ 520) (first : readLE u.mem (nextPlace out rows) 8 = b)
    (stop : readLE u.mem (nextPlace out rows + 16#64) 8 = b + word bytes.length)
    (data : ShaReply.argument u.mem b (word bytes.length) = bytes)
    (next : Pulled p H lib post S base start fs E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  obtain ⟨write, -, apart, readVec, writeVec⟩ := push_places fixed h some
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have vecAt := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨⟨pcE, top, frame, script, tls, df⟩, r1, r15, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, regs, keep, first', last', stop', end'⟩ :=
    fromAltPublish (f := f) (fs := fsV) linked room' frame r3 block size vecAt readVec writeVec
      h.stack.last write apart
  have reg (j : Nat) (some : j ≠ 0 ∧ j ≠ 7) : t.regs j = r j := regs j some.1 some.2
  refine .code path (next t old room last out cap (rows ++ [⟨b, bytes.length, bytes⟩])
    ⟨pcT, (reg 4 (by decide)).trans top, (reg 5 (by decide)).trans frame,
      (reg 12 (by decide)).trans script, tlsT, path.direction.trans df⟩
    ((reg 1 (by decide)).trans r1) ((reg 15 (by decide)).trans r15) stackItems_snoc ?_)
  refine Stage.publish (os := []) (temp := []) fixed ?_ some keep (by simp) (by simp)
    (h.skipKept fixed some (os := []) keep (by simp)) (first'.trans first) last'
    (stop'.trans stop) rfl null short data end'
  rwa [List.append_nil]

/-- The new header gets its block, and the block the contents. -/
private theorem pullFill (fixed : EvalFixed p H lib S base start fs E)
    (i : SideItem H start E side item ptr c bytes)
    (h : Stage H S base start E (side ++ mine) k u.mem n old room last out cap rows
      (scriptBlocks b bytes.length)) (some : rows.length < cap)
    (site : PullSite fs E (evalEntry + 4607) (nextPlace out rows) u) (block : u.regs 7 = b)
    (size : u.regs 14 = word bytes.length) (from_ : u.regs 13 = item)
    (null : bytes.length = 0 ↔ b = 0) (short : bytes.length ≤ 520)
    (next : Pulled p H lib post S base start fs E (side ++ mine) k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  obtain ⟨write, -, -, -, -⟩ := push_places fixed h some
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨header, contents⟩ := i.spans fixed h
  have source := i.later h
  have end_ := source.last
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  have named (pos : 0 < bytes.length) : (b, bytes.length) ∈ scriptBlocks b bytes.length := by
    simp [blocks_some (by omega : bytes.length ≠ 0)]
  have into (pos : 0 < bytes.length) : UserSpan p.writable b bytes.length :=
    fixed.ses.writable h.work (r := (b, bytes.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (named pos)))),
      .refl⟩ (by dsimp only; omega)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨⟨pcE, top, frame, script, tls, df⟩, r1, r15, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, first, stop, rest⟩ := fromAltFill (f := f) (fs := fsV)
    linked room' top frame r3 from_ block size r1 write header (((i.apart h _ mem).1).mono part)
    source.first end_ short (fun pos => by simpa using contents.field 0 1 (by omega))
    (fun pos => by simpa using (into pos).field 0 1 (by omega))
  have dfW := path.direction.trans df
  have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
  have sourceW := i.later staged
  refine .code path ?_
  by_cases few : bytes.length ≤ 1
  · simp only [few, ↓reduceIte, List.forall_mem_cons] at rest
    obtain ⟨pcW, tlsW, r7, r13, ⟨k1, k3, k4, k5, k12, k15, -⟩, same⟩ := rest
    have siteW : PullSite fsV E (evalEntry + 4672) (nextPlace out rows) w :=
      ⟨⟨pcW, k4.trans top, k5.trans frame, k12.trans script, tlsW, dfW⟩, k1.trans r1,
        k15.trans r15, k3.trans r3⟩
    by_cases none : bytes.length = 0
    · rw [ite_eq_left none] at same
      refine pullEnd fixed (same.symm ▸ staged) some siteW r7 r13 null short
        (same.symm ▸ first) (same.symm ▸ stop) ?_ next
      rw [List.length_eq_zero_iff.mp none]
      simp [ShaReply.argument, word]
    have one : bytes.length = 1 := by omega
    rw [ite_eq_right none] at same
    have byte : Changes ((b, bytes.length) :: spots E.sp []) heap w.mem := by
      rw [same]
      exact .store (off := 0) List.mem_cons_self (by omega) (by simp) _ _
    have parts : ∀ q ∈ (b, bytes.length) :: spots E.sp [],
        Part q S ∨ q ∈ scriptBlocks b bytes.length := by simp [spots, named (by omega)]
    have keep0 := staged.placeRead some byte parts 0#64 8 (by decide)
    have keep16 := staged.placeRead some byte parts 16#64 8 (by decide)
    rw [BitVec.add_zero] at keep0
    have filled : Stage H S base start E (side ++ mine) k w.mem n old room last out cap rows
        (scriptBlocks b bytes.length) := by
      rw [blocks_some none] at staged ⊢
      exact staged.fill fixed byte (by simp) (by simp)
    refine pullEnd fixed filled some siteW r7 r13 null short (keep0.trans first)
      (keep16.trans stop) ?_ next
    rw [same]
    exact copied_byte one sourceW.data
  simp only [few, ↓reduceIte] at rest
  obtain ⟨call, dst, src, count⟩ := rest
  have pos : bytes.length ≠ 0 := by omega
  rw [blocks_some pos] at staged
  have saved : Changes (spots E.sp [(56#64, 8)]) heap (storeLE 8 heap (E.sp + 56#64) E.altLast) :=
    .store (off := 0) (List.mem_singleton_self _) (by decide) (by simp) _ _
  have total : Changes (spots E.sp [(56#64, 8), (18446744073709551608#64, 8)]) heap w.mem :=
    (saved.mono (by simp [spots])).trans ((link_changes call).mono (by simp [spots]))
  have stage := staged.changes fixed total (by decide) (by decide)
  have sourceV := i.later stage
  have totalParts : ∀ q ∈ spots E.sp [(56#64, 8), (18446744073709551608#64, 8)],
      Part q S ∨ q ∈ [(b, bytes.length)] := fun q mem => .inl (fixed.frame.slots
    (os := [(56#64, 8), (18446744073709551608#64, 8)]) (by decide) q mem)
  have slotW : readLE w.mem (E.sp + 56#64) 8 = E.altLast :=
    ((link_changes call).read (Clear.apart (r := (E.sp + 56#64, 8))
      (List.forall_mem_singleton.mpr (SlotsApart.spots (r := (18446744073709551608#64, 8))
        (s := (56#64, 8)) (by decide))))).trans (StackReads.eight ..)
  refine stage.copy fixed call dfW (by decide) (by omega) dst src count contents
    (i.outer h).2 fun v siteV result keepV dataV stageV => ?_
  have parts : ∀ q ∈ (b, bytes.length) :: spots E.sp [(18446744073709547512#64, 4096)],
      Part q S ∨ q ∈ [(b, bytes.length)] := List.forall_mem_cons.mpr
    ⟨.inr (List.mem_singleton_self _), fun q mem => .inl
      (fixed.frame.slots (os := [(18446744073709547512#64, 4096)]) (by decide) q mem)⟩
  have field (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE v.mem (nextPlace out rows + o) 8 = readLE heap (nextPlace out rows + o) 8 :=
    (stage.placeRead some keepV parts o 8 fit).trans
      (staged.placeRead some total totalParts o 8 fit)
  have keep0 := field 0#64 (by decide)
  rw [BitVec.add_zero] at keep0
  have keep16 := field 16#64 (by decide)
  have whole := dataV.trans sourceV.data
  have slotV : readLE v.mem (E.sp + 56#64) 8 = E.altLast := by
    refine (keepV.read (Clear.apart (r := (E.sp + 56#64, 8)) (List.forall_mem_cons.mpr
      ⟨(stage.tempAway (r := (b, bytes.length)) (by simp)).mono_right
        (fixed.frame.slot 56#64 8 (by decide)), List.forall_mem_singleton.mpr
          (SlotsApart.spots (r := (18446744073709547512#64, 4096)) (s := (56#64, 8))
            (by decide))⟩))).trans slotW
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have keptV := calleeSaved_all.mp siteV.kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  obtain ⟨pcV, x, e, mV, fsW⟩ := v
  obtain ⟨pcE, topV, -, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, same⟩ := fromAltCopied (f := e) (fs := fsW) (r := x)
    linkedV room' (keptV.2.1.trans frame) slotV
  refine .code pathZ (pullEnd fixed (by rw [same, blocks_some pos]; exact stageV) some
    ⟨⟨pcZ, ?_, ?_, ?_, tlsZ, pathZ.direction.trans dfV⟩, ?_, ?_, ?_⟩ ?_ ?_ null short
    (same.symm ▸ keep0.trans first) (same.symm ▸ keep16.trans stop) (same.symm ▸ whole) next) <;>
    rw [regs]
  · exact topV
  · exact keptV.2.1.trans frame
  · exact keptV.2.2.1.trans script
  · rfl
  · exact keptV.2.2.2.2.2.trans r15
  · exact keptV.1.trans r3
  · exact result
  · exact keptV.2.2.2.1

/-- The copy of the top element goes to the main stack. -/
theorem fromAltPush (fixed : EvalFixed p H lib S base start fs E)
    (i : SideItem H start E side item ptr c bytes)
    (h : Stage H S base start E (side ++ mine) (k + 1 + growth rows.length cap) u.mem n old room
      last out cap rows [])
    (few : rows.length ≤ 4000256) (site : PullSite fs E (evalEntry + 4534) (nextPlace out rows) u)
    (vecAt : u.regs 0 = E.vec) (from_ : u.regs 13 = item) (short : bytes.length ≤ 520)
    (next : Pulled p H lib post S base start fs E (side ++ mine) k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have slot := h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨header, -⟩ := i.spans fixed h
  have source := i.later h
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨⟨pcE, top, frame, script, tls, df⟩, r1, r15, r3⟩ := site
  dsimp only at *
  subst pcE tls
  by_cases full : rows.length = cap
  · rw [growth_full full.ge] at h
    obtain ⟨-, w, path, call, dst, pos, src⟩ := fromAltFull (f := f) (fs := fsV) linked room' top
      frame vecAt r3 from_ slot readVec (h.stack.stop.trans (by rw [nextPlace, full]))
    have stage := h.changes fixed (link_changes call) (by decide) (by decide)
    refine .code path (stage.grow fixed (i.insert fixed stage) call (path.direction.trans df)
      (by decide) dst pos src full few short fun v array a siteV _ stageV => ?_)
    have linkedV := fixed.linked.work fixed.ses stageV.work
    have keptV := calleeSaved_all.mp siteV.kept
    have alt := stageV.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
    have altEnd := stageV.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
    obtain ⟨pcV, x, e, mV, fsW⟩ := v
    obtain ⟨pcE, topV, -, tlsV, dfV⟩ := siteV
    dsimp only at *
    subst pcE tlsV
    obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, same⟩ := fromAltGrown (f := e) (fs := fsW) (r := x)
      linkedV room' (keptV.2.1.trans frame) alt altEnd
    refine .code pathZ (next z old room last array _ _ ⟨pcZ, ?_, ?_, ?_, tlsZ,
      pathZ.direction.trans dfV⟩ ?_ ?_ stackItems_snoc (same.symm ▸ stageV)) <;> rw [regs]
    · exact topV
    · exact keptV.2.1.trans frame
    · exact keptV.2.2.1.trans script
    · rfl
    · rfl
  have some := lt_of_le_of_ne h.stack.fits full
  obtain ⟨write, -, -, -, -⟩ := push_places fixed h some
  obtain ⟨-, w, path, heap, keep, rest⟩ := fromAltBlank (f := f) (fs := fsV) linked room' top
    vecAt r3 from_ readVec h.stack.stop (nextPlace_ne h some) write header source.first
    source.last short
  have dfW := path.direction.trans df
  refine .code path ?_
  by_cases none : bytes.length = 0
  · simp only [none, ↓reduceIte, List.forall_mem_cons] at rest
    obtain ⟨pcW, tlsW, r7, r14, ⟨k1, k3, k4, k5, k12, k13, k15, -⟩, same⟩ := rest
    have stage : Stage H S base start E (side ++ mine) k w.mem n old room last out cap rows
        (scriptBlocks 0 bytes.length) := by
      rw [none, scriptBlocks_none]
      exact Stage.placed (os := []) fixed h.fewer.fewer some (same.symm ▸ keep) (by simp)
        (by simp)
    exact pullFill fixed i stage some ⟨⟨pcW, k4.trans top, k5.trans frame, k12.trans script,
      tlsW, dfW⟩, k1.trans r1, k15.trans r15, k3.trans r3⟩ r7 (r14.trans (by rw [none]))
      (k13.trans from_) (by simp [none]) short next
  simp only [none, ↓reduceIte] at rest
  obtain ⟨call, count⟩ := rest
  have stage : Stage H S base start E (side ++ mine) (k + 1) w.mem n old room last out cap rows
      [] := by
    refine Stage.placed (os := [(18446744073709551608#64, 8)]) fixed h.fewer some ?_
      (by decide) (by decide)
    exact keep.wider.trans (link_changes call).behind
  refine stage.create fixed call dfW (by decide) count (by omega) (by unfold heapLimit; omega)
    fun v siteV nonnull _ stageV => ?_
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have keptV := calleeSaved_all.mp siteV.kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  have alt := stageV.cells (320#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := stageV.cells (328#64, 8, E.altLast) (by simp [EvalCall.cells])
  obtain ⟨pcV, x, e, mV, fsW⟩ := v
  obtain ⟨pcE, topV, -, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  obtain ⟨-, z, pathZ, pcZ, tlsZ, regs, same⟩ := fromAltBlock (f := e) (fs := fsW) (r := x)
    linkedV room' (keptV.2.1.trans frame) alt altEnd
  refine .code pathZ (pullFill (b := x 0) fixed i (by rw [same, blocks_some none]; exact stageV)
    some ⟨⟨pcZ, ?_, ?_, ?_, tlsZ, pathZ.direction.trans dfV⟩, ?_, ?_, ?_⟩ ?_ ?_ ?_
    ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩ short next) <;> rw [regs]
  · exact topV
  · exact keptV.2.1.trans frame
  · exact keptV.2.2.1.trans script
  · rfl
  · rfl
  · exact keptV.1.trans r3
  · rfl
  · exact keptV.2.2.2.2.1
  · exact keptV.2.2.2.1.trans from_

end BtcLean.Impl.ISA.X86.Interpreter
