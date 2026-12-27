import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalFromAltCode
import BtcLean.Impl.ISA.RV64.CoreEvalFromAltCopyCode
import BtcLean.Impl.ISA.RV64.CoreEvalSideItem
import BtcLean.Impl.ISA.RV64.CoreEvalToAltPlace

/-!
  # The copy from the alternative stack on RV64

  Checked claims:
  * `fromAltPush`: the handler reaches the code that shortens the alternative
    stack with a copy of its top element on the main stack. It uses at most
    two requests.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State put_apply readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out item ptr b : Word} {E : EvalCall}
  {mine side : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop}
  {stack : List (List UInt8)}

/-- What follows the push. The registers hold both ends of the alternative
stack. -/
def Pulled (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall) (mine : List (Word × Nat)) (k n : Nat)
    (stack : List (List UInt8)) : Prop :=
  ∀ v old room last out cap rows, EvalSite E (evalEntry + 3294) v → v.regs 13 = E.altLast →
    v.regs 26 = E.altFirst → stackItems rows = stack →
    Stage H S base start E mine k v.mem n old room last out cap rows [] → Served p lib post v

/-- The registers while the copy is made. -/
structure PullSite (E : EvalCall) (pc place : Word) (v : State) : Prop where
  /-- The registers of the loop. -/
  site : EvalSite E pc v
  /-- The end of the alternative stack. -/
  altLast : v.regs 13 = E.altLast
  /-- The start of the alternative stack. -/
  altFirst : v.regs 26 = E.altFirst
  /-- The new header. -/
  place : v.regs 20 = place

/-- The new header can be written. -/
private theorem placeWrite (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) : Span p.writable (nextPlace out rows) 24 := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  exact fixed.ses.writable h.work (r := (nextPlace out rows, 24))
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩

/-- The contents are in place, and the push is finished. -/
private theorem pullEnd (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows
      (scriptBlocks b bytes.length)) (some : rows.length < cap)
    (site : PullSite E (evalEntry + 3282) (nextPlace out rows) u) (block : u.regs 15 = b)
    (size : u.regs 8 = word bytes.length) (null : bytes.length = 0 ↔ b = 0)
    (short : bytes.length ≤ 520) (first : readLE u.mem (nextPlace out rows) 8 = b)
    (stop : readLE u.mem (nextPlace out rows + 16#64) 8 = b + word bytes.length)
    (data : ShaReply.argument u.mem b (word bytes.length) = bytes)
    (next : Pulled p H lib post S base start E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have outer := (nextPlace_apart h some).1
  have write := placeWrite fixed h some
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, r13, r26, r20⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, pcT, kept, t13, t26, keep, first', last', stop', end'⟩ :=
    fromAltPublish linked hold.all.2.2.2.1 r20 block size
      (span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩)
      (span_part fixed.ses.write fixed.inside fixed.ses.gap) fixed.vecEven h.stack.last write
      (place_even h.even rows) (outer.mono_right fixed.inside).symm
  refine .code path (next t old room last out cap (rows ++ [⟨b, bytes.length, bytes⟩])
    ⟨pcT, hold.keep kept⟩ (t13.trans r13) (t26.trans r26) stackItems_snoc ?_)
  refine Stage.publish (os := []) (temp := []) fixed ?_ some keep (by simp) (by simp)
    (first'.trans first) last' (stop'.trans stop) rfl null short data end'
  rwa [List.append_nil]

/-- The new header gets its block, and the block the contents. -/
private theorem pullFill (fixed : EvalFixed p H lib S base start cell E)
    (i : SideItem H start E side item ptr c bytes)
    (h : Stage H S base start E (side ++ mine) k u.mem n old room last out cap rows
      (scriptBlocks b bytes.length)) (some : rows.length < cap)
    (site : PullSite E (evalEntry + 3234) (nextPlace out rows) u) (block : u.regs 15 = b)
    (size : u.regs 25 = word bytes.length) (from_ : u.regs 8 = item)
    (null : bytes.length = 0 ↔ b = 0) (short : bytes.length ≤ 520)
    (next : Pulled p H lib post S base start E (side ++ mine) k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have write := placeWrite fixed h some
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  obtain ⟨header, contents⟩ := i.spans fixed h
  have source := i.later h
  have end_ := source.last
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  have named (pos : bytes.length ≠ 0) : (b, bytes.length) ∈ scriptBlocks b bytes.length := by
    simp [blocks_some pos]
  have into (pos : bytes.length ≠ 0) : Span p.writable b bytes.length :=
    fixed.ses.writable h.work (r := (b, bytes.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (named pos)))),
      .refl⟩
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, r13, r26, r20⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨w, path, heap, keep, first, stop, kept, regs, rest⟩ := fromAltFill linked room'
    hold.all.1 from_ r20 block size r13 r26 write (place_even h.even rows) header i.even
    (((i.apart h _ mem).1).mono part) source.first end_ short
    (fun pos => ⟨Nat.mod_one _, by simpa using contents.field 0 1 (by omega)⟩)
    (fun pos => ⟨Nat.mod_one _, by simpa using (into pos).field 0 1 (by omega)⟩)
  have staged := h.placed (os := []) fixed some keep (by simp) (by simp)
  have sourceW := i.later staged
  have holdW := hold.keep kept
  have w8 : w.regs 8 = word bytes.length := regs (8, word bytes.length) (by simp)
  have w20 : w.regs 20 = nextPlace out rows := regs (20, nextPlace out rows) (by simp)
  have w26 : w.regs 26 = E.altFirst := regs (26, E.altFirst) (by simp)
  refine .code path ?_
  by_cases few : bytes.length ≤ 1
  · simp only [few, ↓reduceIte] at rest
    obtain ⟨pcW, w15, w13, same⟩ := rest
    have siteW : PullSite E (evalEntry + 3282) (nextPlace out rows) w :=
      ⟨⟨pcW, holdW⟩, w13, w26, w20⟩
    by_cases none : bytes.length = 0
    · rw [ite_eq_left none] at same
      refine pullEnd fixed (same.symm ▸ staged) some siteW w15 w8 null short
        (same.symm ▸ first) (same.symm ▸ stop) ?_ next
      rw [List.length_eq_zero_iff.mp none]
      simp [ShaReply.argument, word]
    have one : bytes.length = 1 := by omega
    rw [ite_eq_right none] at same
    have byte : Changes ((b, bytes.length) :: spots E.sp []) heap w.mem := by
      rw [same]
      exact .store (off := 0) List.mem_cons_self (by omega) (by simp) _ _
    have parts : ∀ q ∈ (b, bytes.length) :: spots E.sp [],
        Part q S ∨ q ∈ scriptBlocks b bytes.length := by simp [spots, named none]
    have keep0 := staged.placeRead some byte parts 0#64 8 (by decide)
    have keep16 := staged.placeRead some byte parts 16#64 8 (by decide)
    rw [BitVec.add_zero] at keep0
    have filled : Stage H S base start E (side ++ mine) k w.mem n old room last out cap rows
        (scriptBlocks b bytes.length) := by
      rw [blocks_some none] at staged ⊢
      exact staged.fill fixed byte (by simp) (by simp)
    refine pullEnd fixed filled some siteW w15 w8 null short (keep0.trans first)
      (keep16.trans stop) ?_ next
    rw [same]
    exact single_byte one sourceW.data
  simp only [few, ↓reduceIte] at rest
  obtain ⟨same, pcW, link, dst, src, count⟩ := rest
  have pos : bytes.length ≠ 0 := by omega
  rw [blocks_some pos] at staged
  have saved : Changes (spots E.sp [(120#64, 8)]) heap w.mem := by
    rw [same]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (by simp) _ _
  have stage := staged.changes fixed saved (by decide) (by decide)
  have sourceV := i.later stage
  have savedParts : ∀ q ∈ spots E.sp [(120#64, 8)], Part q S ∨ q ∈ [(b, bytes.length)] :=
    fun q mem => .inl ((E.slots (os := [(120#64, 8)]) (by decide) q mem).trans fixed.frame.inside)
  have slotW : readLE w.mem (E.sp + 120#64) 8 = E.altLast := by
    rw [same]
    exact X86.StackReads.eight ..
  refine stage.copy fixed ⟨pcW, rfl, link, holdW.all.1, fun _ _ => rfl⟩ (by decide) (by omega) dst
    src count contents (i.outer h).2 fun v siteV result keepV dataV stageV => ?_
  have parts : ∀ q ∈ (b, bytes.length) :: spots E.sp [(18446744073709547520#64, 4096)],
      Part q S ∨ q ∈ [(b, bytes.length)] := List.forall_mem_cons.mpr
    ⟨.inr (List.mem_singleton_self _), fun q mem => .inl
      ((E.slots (os := [(18446744073709547520#64, 4096)]) (by decide) q mem).trans
        fixed.frame.inside)⟩
  have field (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE v.mem (nextPlace out rows + o) 8 = readLE heap (nextPlace out rows + o) 8 :=
    (stage.placeRead some keepV parts o 8 fit).trans
      (staged.placeRead some saved savedParts o 8 fit)
  have keep0 := field 0#64 (by decide)
  rw [BitVec.add_zero] at keep0
  have keep16 := field 16#64 (by decide)
  have whole := dataV.trans sourceV.data
  have slotV : readLE v.mem (E.sp + 120#64) 8 = E.altLast := by
    refine (keepV.read (Clear.apart (r := (E.sp + 120#64, 8)) (List.forall_mem_cons.mpr
      ⟨(stage.tempAway (r := (b, bytes.length)) (by simp)).mono_right
        (fixed.frame.slot 120#64 8 (by decide)), List.forall_mem_singleton.mpr
          (SlotsApart.spots (r := (18446744073709547520#64, 4096)) (s := (120#64, 8))
            (by decide))⟩))).trans slotW
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have holdV := holdW.back siteV
  obtain ⟨pcV, x, mV⟩ := v
  obtain ⟨pcE, topV, keptV⟩ := siteV
  dsimp only at *
  subst pcE
  obtain ⟨z, pathZ, rfl⟩ := fromAltCopied (r := x) linkedV room' holdV.all.1 slotV
  exact .code pathZ (pullEnd fixed (by rw [blocks_some pos]; exact stageV) some
    ⟨⟨rfl, holdV.keep (by simp [evalKept, put_apply])⟩, by simp [put_apply],
      by simpa [put_apply] using (keptV 26 (by decide)).trans w26,
      by simpa [put_apply] using (keptV 20 (by decide)).trans w20⟩
    (by simpa [put_apply] using result)
    (by simpa [put_apply] using (keptV 8 (by decide)).trans w8) null short (keep0.trans first)
    (keep16.trans stop) whole next)

/-- The copy of the top element goes to the main stack. -/
theorem fromAltPush (fixed : EvalFixed p H lib S base start cell E)
    (i : SideItem H start E side item ptr c bytes)
    (h : Stage H S base start E (side ++ mine) (k + 1 + growth rows.length cap) u.mem n old room
      last out cap rows [])
    (few : rows.length ≤ 4000000) (site : PullSite E (evalEntry + 3174) (nextPlace out rows) u)
    (from_ : u.regs 8 = item) (stop : u.regs 14 = out + word (24 * cap))
    (short : bytes.length ≤ 520)
    (next : Pulled p H lib post S base start E (side ++ mine) k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  obtain ⟨header, -⟩ := i.spans fixed h
  have source := i.later h
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, r13, r26, r20⟩ := site
  dsimp only at *
  subst pcE
  by_cases full : rows.length = cap
  · rw [growth_full full.ge] at h
    obtain ⟨w, path, pcW, link, keptW, dst, pos, src, same⟩ := fromAltFull linked
      hold.all.2.2.2.1 from_ r20 (stop.trans (by rw [nextPlace, full]))
    have holdW := hold.keep keptW
    rw [← same] at h
    refine .code path (h.grow fixed (i.insert fixed h)
      ⟨pcW, rfl, link, holdW.all.1, fun _ _ => rfl⟩ (by decide) dst pos src full
      (few.trans (by decide)) short
      fun v array a siteV _ stageV => ?_)
    have linkedV := fixed.linked.work fixed.ses stageV.work
    have holdV := holdW.back siteV
    have alt := stageV.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
    have altEnd := stageV.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])
    obtain ⟨pcV, x, mV⟩ := v
    obtain ⟨pcE, -, -⟩ := siteV
    dsimp only at *
    subst pcE
    obtain ⟨z, pathZ, pcZ, keptZ, z13, z26, same⟩ := fromAltGrown (r := x) linkedV room'
      holdV.all.1 alt altEnd
    exact .code pathZ (next z old room last array _ _ ⟨pcZ, holdV.keep keptZ⟩ z13 z26
      stackItems_snoc (same.symm ▸ stageV))
  have some := lt_of_le_of_ne h.stack.fits full
  rw [growth_free some] at h
  have write := placeWrite fixed h some
  obtain ⟨w, path, keep, kept, regs, rest⟩ := fromAltBlank linked from_ r20 stop
    (nextPlace_ne h some) write (place_even h.even rows) header i.even source.first source.last
    short
  have holdW := hold.keep kept
  have w8 : w.regs 8 = item := regs (8, item) (by simp)
  have w20 : w.regs 20 = nextPlace out rows := regs (20, nextPlace out rows) (by simp)
  have w25 : w.regs 25 = word bytes.length := regs (25, word bytes.length) (by simp)
  have stage := Stage.placed (os := []) fixed (h.fewer (j := 1)) some keep (by simp) (by simp)
  refine .code path ?_
  by_cases none : bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcW, w13, w26, w15⟩ := rest
    refine pullFill (b := 0) (old := old) (room := room) (last := last) fixed i ?_ some
      ⟨⟨pcW, holdW⟩, w13.trans r13, w26.trans r26, w20⟩ w15 w25 w8 (by simp [none]) short next
    rw [none, scriptBlocks_none]
    exact stage.fewer
  simp only [none, ↓reduceIte] at rest
  obtain ⟨pcW, link, count⟩ := rest
  refine stage.create fixed ⟨pcW, rfl, link, holdW.all.1, fun _ _ => rfl⟩ (by decide) count
    (by omega) (by unfold heapLimit; omega) fun v siteV nonnull _ stageV => ?_
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have holdV := holdW.back siteV
  have alt := stageV.cells (336#64, 8, E.altFirst) (by simp [EvalCall.cells])
  have altEnd := stageV.cells (344#64, 8, E.altLast) (by simp [EvalCall.cells])
  obtain ⟨pcV, x, mV⟩ := v
  obtain ⟨pcE, topV, keptV⟩ := siteV
  dsimp only at *
  subst pcE
  obtain ⟨z, pathZ, rfl⟩ := fromAltBlock (r := x) linkedV room' holdV.all.1 alt altEnd
  exact .code pathZ (pullFill (b := x 10) fixed i (by rw [blocks_some none]; exact stageV)
    some ⟨⟨rfl, holdV.keep (by simp [evalKept, put_apply])⟩, by simp [put_apply],
      by simp [put_apply], by simpa [put_apply] using (keptV 20 (by decide)).trans w20⟩
    (by simp [put_apply]) (by simpa [put_apply] using (keptV 25 (by decide)).trans w25)
    (by simpa [put_apply] using (keptV 8 (by decide)).trans w8)
    ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩ short next)

end BtcLean.Impl.ISA.RV64.CoreEval
