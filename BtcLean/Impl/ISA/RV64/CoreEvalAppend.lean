import BtcLean.Impl.ISA.ChangesSplit
import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalRegrown
import BtcLean.Impl.ISA.RV64.CoreEvalTop

/-!
  # Adding an element to the script stack on RV64

  This joins the steps of one place in EvalScript that adds an element with
  the storage calls between them. It is used five times.

  Checked claims:
  * `Stage.append`: the stack has one more element with the contents of the
    vector. It does not matter whether there was room for its header.
  * At most two requests are used.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out t item ask copied grew b : Word} {E : EvalCall}
  {mine temp os news : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u v : State} {post Fin : State → Prop}
  {spill : List (Word × Nat × Word)} {one two three vals : List (Nat × Word)}

/-- The values survive a call. -/
theorem Regs.back {sp pc : Word} (h : Regs vals g) (site : CallSite sp g pc v)
    (held : ∀ v ∈ vals, v.1 ∈ saved) : Regs vals v.regs :=
  fun w mem => (site.kept w.1 (held w mem)).trans (h w mem)

/-- Everything that may change while an element is added. -/
def appendRanges (E : EvalCall) (out : Word) (cap : Nat) (os : List (Word × Nat)) :
    List (Word × Nat) := growRanges (E.sp - 112#64) E.vec out cap ++ spots E.sp os

/-- A constant is not in the storage of the call. -/
theorem StaticWord.block {a w : Word} {i : Nat} {q r : Word × Nat}
    (h : StaticWord p H S base a i w) (work : HeapWork H S base m mine k) (mem : q ∈ mine)
    (part : Part r q) : Apart r (a, i) :=
  fun x hit other => work.fresh q mem x (part x hit) (Heap.Owned.hit (r := (a, i)) h.owned other)

/-- The source is unchanged while only these ranges change. -/
theorem Item.kept (h : Item p H S E m out cap item t c bytes)
    (gap : ∀ o ∈ os, Part (E.sp + o.1, o.2) S ∧ Apart (E.sp + o.1, o.2) (item, 24))
    (keep : H.Keeps (appendRanges E out cap os) m heap) :
    readLE heap item 8 = t ∧ readLE heap (item + 8#64) 8 = t + word bytes.length ∧
      ShaReply.argument heap t (word bytes.length) = bytes := by
  have clear : Clear (appendRanges E out cap os) item 24 := Clear.apart (r := (item, 24)) (by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.headerClear r mem
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact (gap o own).2)
  have clear0 : Clear (appendRanges E out cap os) item 8 := by
    simpa using clear.field 0 8 (by decide)
  have value := h.source.count
  refine ⟨(keep.read (h.headerOwned.head 8 (by decide)) clear0).trans h.source.first,
    (keep.read (h.headerOwned.field 8 8 (by decide)) (clear.field 8 8 (by decide))).trans
      h.source.last, (keep.argument (value.symm ▸ h.contentsOwned) ?_).trans h.source.data⟩
  rw [value]
  refine Clear.apart (r := (t, bytes.length)) fun r mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact h.contentsClear r mem
  · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact h.contentsAway.mono (gap o own).1

/-- The words that the code reads. -/
theorem Stage.appending (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (source : readLE m item 8 = t ∧ readLE m (item + 8#64) 8 = t + word bytes.length) :
    Appending p E out cap rows.length item t bytes.length m :=
  ⟨fixed.linked.work fixed.ses h.work, h.cells, h.stack.first, h.stack.last, h.stack.stop, source.1,
    source.2, fixed.third.now h.work⟩

/-- The next header is not the end of the outer block. -/
theorem nextPlace_ne (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) : nextPlace out rows ≠ out + word (24 * cap) := by
  have := h.stack.small
  intro eq
  have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp eq)
  rw [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
  omega

/-- The ranges of the new element. -/
theorem Stage.appendRoom (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (some : rows.length < cap) (source : Item p H S E heap out cap item t c bytes) :
    AppendRoom p E out cap rows.length item := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  obtain ⟨outer, -⟩ := nextPlace_apart h some
  have own := List.mem_append_left mine mem
  have pos : 24 * cap ≠ 0 := by omega
  exact ⟨fixed.frame.room fixed.ses, nextPlace_ne h some,
    fixed.ses.writable h.work (r := (nextPlace out rows, 24)) ⟨_, List.mem_cons_of_mem _ own, part⟩,
    place_even h.even rows, (outer.mono_right fixed.frame.inside).symm,
    (outer.mono_right fixed.inside).symm,
    (source.headerClear (out, 24 * cap) (by simp [growRanges, blocks_some pos])).mono part,
    fixed.third.block h.work own part, span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩,
    span_part fixed.ses.write fixed.inside fixed.ses.gap, fixed.vecEven, fixed.apart,
    fixed.third.away.mono fixed.inside, source.header, source.itemEven, fixed.third.read⟩

/-- What follows when the element has been added. -/
def Appended (p : Permissions) (H : Heap (Data p)) (lib : Library) (post Fin : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine temp os : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (out : Word) (cap : Nat) (rows : List StackRow) (bytes : List UInt8) (before : Memory) : Prop :=
  ∀ v array more a, Fin v → H.Keeps (appendRanges E out cap os) before v.mem →
    Stage H S base start E mine k v.mem n old room last array more
      (rows ++ [⟨a, bytes.length, bytes⟩]) temp → Served p lib post v

/-- The stack below the body is in the range of the growing insertion. -/
theorem callRange_grow : Part (callRange E.sp) (growRange (E.sp - 112#64)) := by
  have := growRange_slot (sp := E.sp - 112#64) (112#64 + 18446744073709547520#64) 4096 (by decide)
  rwa [← BitVec.add_assoc, BitVec.sub_add_cancel] at this

/-- The conditions on the slots that the code of a push uses. -/
def SpillSlots (E : EvalCall) (item : Word) (os : List (Word × Nat))
    (spill : List (Word × Nat × Word)) : Prop :=
  (∀ o ∈ os, (∀ z ∈ stageSlots, SlotsApart o z) ∧ (o.1 + 65776#64).toNat + o.2 ≤ 67520 ∧
    Apart (E.sp + o.1, o.2) (item, 24)) ∧
  ∀ v ∈ spill, (v.1 + 65776#64).toNat + v.2.1 ≤ 67520 ∧
    SlotsApart (18446744073709547520#64, 4096) (v.1, v.2.1)

/-- The element is in place and becomes part of the stack. -/
private theorem appendDone (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows
      (scriptBlocks b bytes.length ++ temp))
    (some : rows.length < cap) (short : bytes.length ≤ 520)
    (null : bytes.length = 0 ↔ b = 0)
    (keep : Changes [(nextPlace out rows, 24), (E.vec + 8#64, 8)] m v.mem)
    (written : Written E (nextPlace out rows) b bytes.length v.mem)
    (data : ShaReply.argument m b (word bytes.length) = bytes)
    (trail : HeapTrail H (appendRanges E out cap os) heap m news) (fin : Fin v)
    (next : Appended p H lib post Fin S base start E mine temp os k n old room last out cap rows
      bytes heap) : Served p lib post v := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  have pos : 24 * cap ≠ 0 := by omega
  refine next v out cap b fin (trail.changes keep ?_ ?_).keeps
    (h.publish (os := []) fixed some keep (by simp) (by simp) written.1 written.2.1 written.2.2.1
      rfl
      null short data written.2.2.2)
  · refine List.forall_mem_cons.mpr ⟨h.work.owned (r := (nextPlace out rows, 24))
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩, List.forall_mem_singleton.mpr
      (h.work.owned (r := (E.vec + 8#64, 8)) ⟨S, List.mem_cons_self,
        (vecEnd E).trans fixed.inside⟩)⟩
  · refine List.forall_mem_cons.mpr ⟨⟨(out, 24 * cap), ?_, part⟩,
      List.forall_mem_singleton.mpr ⟨(E.vec, 24), ?_, vecEnd E⟩⟩ <;>
    simp [appendRanges, growRanges, blocks_some pos]

/-- Changes on the shared stack and in the new block keep the bound. -/
private theorem appendTrail (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (trail : HeapTrail H (appendRanges E out cap os) heap m news) {out' : Memory}
    {rs : List (Word × Nat)} (keep : Changes rs m out')
    (inside : ∀ r ∈ rs, r ∈ news ∧ r ∈ temp ∨ r = callRange E.sp ∨
      r = (nextPlace out rows, 24)) (some : rows.length < cap) (low : Part (callRange E.sp) S) :
    HeapTrail H (appendRanges E out cap os) heap out' news := by
  obtain ⟨mem, part, -⟩ := nextPlace_inside h some
  have pos : 24 * cap ≠ 0 := by omega
  refine trail.changes keep (fun r own => ?_) fun r own => ?_
  · rcases inside r own with ⟨-, own⟩ | rfl | rfl
    · exact h.tempOwned own
    · exact h.work.owned ⟨S, List.mem_cons_self, low⟩
    · exact h.work.owned ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩
  · rcases inside r own with ⟨own, -⟩ | rfl | rfl
    · exact ⟨r, List.mem_append_right _ own, .refl⟩
    · exact ⟨growRange (E.sp - 112#64), by simp [appendRanges, growRanges], callRange_grow⟩
    · exact ⟨(out, 24 * cap), by simp [appendRanges, growRanges, blocks_some pos], part⟩

/-- From the block of the new element to the end. -/
private theorem appendFill {r : Nat → Word} (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows
      (scriptBlocks b bytes.length ++ temp))
    (source : Item p H S E heap out cap item t c bytes) (some : rows.length < cap)
    (short : bytes.length ≤ 520) (slots : SpillSlots E item os spill)
    (code : AppendCode p E out cap rows.length item t bytes.length u ask copied grew os spill one
      two three Fin)
    (null : bytes.length = 0 ↔ b = 0)
    (trail : HeapTrail H (appendRanges E out cap os) heap m (scriptBlocks b bytes.length))
    (cells : Cells m E.sp spill) (hold : EvalHold E r) (regs : Regs one r) (block : r 15 = b)
    (next : Appended p H lib post Fin S base start E mine temp os k n old room last out cap rows
      bytes heap) : Served p lib post ⟨ask + 2#64, r, m⟩ := by
  have inS (o : Word × Nat) (mem : o ∈ os) : Part (E.sp + o.1, o.2) S :=
    fixed.frame.slot o.1 o.2 (slots.1 o mem).2.1
  have gap : ∀ o ∈ os, Part (E.sp + o.1, o.2) S ∧ Apart (E.sp + o.1, o.2) (item, 24) :=
    fun o mem => ⟨inS o mem, (slots.1 o mem).2.2⟩
  have low : Part (callRange E.sp) S := fixed.frame.slot _ _ (by decide)
  obtain ⟨first, end_, data⟩ := source.kept gap trail.keeps
  have ranges := h.appendRoom fixed some source
  obtain ⟨outer, others⟩ := nextPlace_apart h some
  have ownBlock (pos : bytes.length ≠ 0) : (b,
    bytes.length) ∈ scriptBlocks b bytes.length ++ temp :=
    List.mem_append_left _ (by rw [blocks_some pos]; exact List.mem_singleton_self _)
  have mineBlock (pos : bytes.length ≠ 0) :
      (b, bytes.length) ∈ stageBlocks old room out cap rows (scriptBlocks b bytes.length ++ temp) ++
        mine := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
          (ownBlock pos)))
  have contents (pos : bytes.length ≠ 0) : Apart (b, bytes.length) (t, bytes.length) := by
    refine trail.apart (by rw [blocks_some pos]; exact List.mem_singleton_self _)
      source.contentsOwned fun q mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · exact source.contentsClear q mem
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact source.contentsAway.mono (inS o own)
  have byte : bytes.length = 1 → DataAccess p.readable t 1 ∧ DataAccess p.writable b 1 ∧
      Apart (b, 1) E.range ∧ Apart (b, 1) (E.vec, 24) ∧
      Apart (b, 1) (placeAt out rows.length, 24) ∧ Apart (b, 1) (thirdAt, 8) ∧
      Apart (b, 1) (t, 1) ∧ Apart (b, 1) (item, 24) ∧
      Apart (placeAt out rows.length, 24) (t, 1) := by
    intro one
    have pos : bytes.length ≠ 0 := by omega
    have away := h.tempAway (ownBlock pos)
    have write := fixed.ses.writable h.work (r := (b, bytes.length))
      ⟨_, List.mem_cons_of_mem _ (mineBlock pos), .refl⟩
    have apart := contents pos
    have ratio := fixed.third.block h.work (mineBlock pos) .refl
    have place := others _ (List.mem_append_right _ (List.mem_append_right _ (ownBlock pos)))
    have header : Apart (b, bytes.length) (item, 24) := by
      refine trail.apart (by rw [blocks_some pos]; exact List.mem_singleton_self _)
        source.headerOwned fun q mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · exact source.headerClear q mem
      · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
        exact (gap o own).2
    obtain ⟨mem, part, -⟩ := nextPlace_inside h some
    have clear := (source.contentsClear (out, 24 * cap) (by
      simp [growRanges, blocks_some (show 24 * cap ≠ 0 by omega)])).mono part
    have read := source.contents
    rw [one] at away write apart ratio place header clear read
    exact ⟨⟨Nat.mod_one _, read⟩, ⟨Nat.mod_one _, write⟩, away.mono_right fixed.frame.inside,
      away.mono_right fixed.inside, place.symm, ratio, apart, header, clear⟩
  obtain ⟨z, path, rest⟩ := code.store r m b (h.appending fixed ⟨first,
    end_⟩) ranges cells hold regs
    block byte
  refine .code path ?_
  by_cases few : bytes.length ≤ 1
  · rw [ite_eq_left few] at rest
    obtain ⟨keep, written, same, fin⟩ := rest
    by_cases none : bytes.length = 0
    · refine appendDone fixed h some short null (keep.parts ?_) written
        (by simp [ShaReply.argument, word, List.length_eq_zero_iff.mp none]) trail fin next
      refine List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, fun x hit => ?_⟩,
        fun q mem => ⟨q, mem, .refl⟩⟩
      exact absurd hit (by simp [Hits, none])
    have single : bytes.length = 1 := by omega
    obtain ⟨mid, keep1, keep2, equal⟩ := keep.split
    have h' := h
    rw [blocks_some none] at h' trail
    have filled : Stage H S base start E mine k mid n old room last out cap rows
        (scriptBlocks b bytes.length ++ temp) := by
      rw [blocks_some none]
      exact h'.fill (os := []) fixed keep1 (by simp) (by simp)
    refine appendDone fixed filled some short null keep2 written ?_
      (appendTrail h' trail keep1 (by simp) some low) fin next
    rw [single] at data equal ⊢
    rw [← data, slice_one, slice_one]
    congr 2
    exact (equal b (by simp [Hits])).trans (same single)
  rw [ite_eq_right few] at rest
  obtain ⟨keep, first', stop', holdZ, regsZ, pc, link, x10, x11, x12⟩ := rest
  have pos : bytes.length ≠ 0 := by omega
  rw [blocks_some pos] at h trail
  have h1 := h.placed (os := []) fixed some keep (by simp) (by simp)
  have trail1 := appendTrail h trail keep (fun r mem => .inr (.inr (List.mem_singleton.mp mem)))
    some low
  refine h1.copy fixed ⟨pc, rfl, link, holdZ.all.1, fun _ _ => rfl⟩ code.even.2.1 (by omega) x10 x11
    x12 source.contents source.contentsAway fun w site x10W keepW same h2 => ?_
  have trail2 := appendTrail h1 trail1 keepW (by simp [spots, callRange]) some low
  obtain ⟨firstW, endW, -⟩ := source.kept gap trail2.keeps
  have dataW := same.trans (source.kept gap trail1.keeps).2.2
  have inside : ∀ q ∈ (b, bytes.length) :: spots E.sp [(18446744073709547520#64, 4096)],
      Part q S ∨ q ∈ (b, bytes.length) :: temp :=
    List.forall_mem_cons.mpr ⟨.inr List.mem_cons_self, List.forall_mem_singleton.mpr (.inl low)⟩
  have read0 := h1.placeRead some keepW inside 0#64 8 (by decide)
  rw [BitVec.add_zero] at read0
  obtain ⟨y, pathY, keepY, written, fin⟩ := code.finish w.regs w.mem b (by omega)
    (h2.appending fixed ⟨firstW, endW⟩) (h2.appendRoom fixed some source) (read0.trans first')
    ((h1.placeRead some keepW inside 16#64 8 (by decide)).trans stop') (holdZ.back site)
    (regsZ.back site fun v mem => code.kept v (by simp [mem])) x10W
  rw [← site.pc] at pathY
  have h3 : Stage H S base start E mine k w.mem n old room last out cap rows
      (scriptBlocks b bytes.length ++ temp) := by rwa [blocks_some pos]
  exact .code pathY (appendDone fixed h3 some short null keepY written dataW trail2 fin next)

/-- After an opcode has popped an element there is room for a new one in the
same block. -/
theorem Stage.spacious (h : Stage H S base start E mine (k + 2) m n old room last out cap rows temp)
    (free : rows.length < cap) :
    Stage H S base start E mine (k + 1 + growth rows.length cap) m n old room last out cap rows
      temp :=
  h.less (by rw [growth_free free])

/-- One element is added to the script stack. -/
theorem Stage.append (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1 + growth rows.length cap) u.mem n old room last out cap
      rows temp)
    (source : Item p H S E u.mem out cap item t c bytes) (short : bytes.length ≤ 520)
    (few : rows.length ≤ 4000256) (slots : SpillSlots E item os spill)
    (code : AppendCode p E out cap rows.length item t bytes.length u ask copied grew os spill one
      two three Fin)
    (next : Appended p H lib post Fin S base start E mine temp os k n old room last out cap rows
      bytes u.mem) : Served p lib post u := by
  have reads := And.intro source.source.first source.source.last
  by_cases some : rows.length < cap
  · rw [growth_free some] at h
    have ranges := h.appendRoom fixed some source
    obtain ⟨mem, part, -⟩ := nextPlace_inside h some
    have low : Part (callRange E.sp) S := fixed.frame.slot _ _ (by decide)
    have fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520 := fun o mem => (slots.1 o mem).2.1
    obtain ⟨z, path, keep, cells, hold, regs, rest⟩ := code.enter (h.appending fixed reads) ranges
    refine .code path ?_
    have h1 := h.placed fixed some keep (fun o mem => (slots.1 o mem).1) fit
    have trail1 : HeapTrail H (appendRanges E out cap os) u.mem z.mem [] := by
      refine HeapTrail.start.changes keep (List.forall_mem_cons.mpr ⟨h.work.owned
        (r := (nextPlace out rows, 24)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem),
          part⟩, fixed.frame.owned h.work fit⟩) (List.forall_mem_cons.mpr ⟨⟨(out, 24 * cap), ?_,
          part⟩, fun q own => ⟨q, ?_, .refl⟩⟩)
      · simp [appendRanges, growRanges, blocks_some (show 24 * cap ≠ 0 by omega)]
      · simp [appendRanges, own]
    by_cases none : bytes.length = 0
    · rw [ite_eq_left none] at rest
      have blocks : scriptBlocks 0 bytes.length = [] := ite_eq_left none
      have := appendFill (b := 0) (r := z.regs) (m := z.mem) (k := k) fixed
        (by rw [blocks]; exact h1.less (by omega)) source some short slots code (by simp [none])
        (by rw [blocks]; exact trail1) cells hold regs rest.2 next
      rwa [← rest.1] at this
    rw [ite_eq_right none] at rest
    obtain ⟨pc, link, x10⟩ := rest
    refine Stage.ask (k := k + 1) fixed h1 ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ code.even.1
      x10 (by omega) (by unfold heapLimit; omega) fun v site effect h2 => ?_
    have blocks : scriptBlocks (v.regs 10) bytes.length = [(v.regs 10, bytes.length)] :=
      blocks_some none
    have trail2 := trail1.grant effect (List.forall_mem_singleton.mpr
      ⟨growRange (E.sp - 112#64), by simp [appendRanges, growRanges], callRange_grow⟩)
    have cells2 : Cells v.mem E.sp spill := fun w mem => by
      have facts := slots.2 w mem
      exact (effect.keeps.read (h1.work.owned (r := (E.sp + w.1, w.2.1)) ⟨S, List.mem_cons_self,
        fixed.frame.slot _ _ facts.1⟩) (Clear.apart (r := (E.sp + w.1, w.2.1))
          (List.forall_mem_singleton.mpr facts.2.spots))).trans (cells w mem)
    obtain ⟨y, path, eq⟩ := code.taken v.regs v.mem (fixed.linked.work fixed.ses h2.work)
    rw [← site.pc] at path
    refine .code path ?_
    rw [eq]
    refine appendFill (b := v.regs 10) (k := k) fixed
      (by rw [blocks]; exact h2.fewer) source some short slots code
      ⟨fun eq => absurd eq none, fun eq => absurd eq effect.nonzero⟩ (by rw [blocks]; exact trail2)
      cells2 ((hold.back site).keep (by simp [evalKept, put_apply])) (fun w mem => ?_)
      (by simp [put_apply]) next
    have held := code.kept w (by simp [mem])
    have other : w.1 ≠ 15 := by rintro eq; rw [eq] at held; simp [saved] at held
    simpa [put_apply, other] using
      (regs.back site fun v mem => code.kept v (by simp [mem])) w mem
  · have full : rows.length = cap := by have := h.stack.fits; omega
    obtain ⟨z, path, mem, hold, regs, pc, link, x10, x11, x12⟩ :=
      code.full full (h.appending fixed reads)
    refine .code path ?_
    rw [← mem] at h source
    rw [growth_full full.ge] at h
    refine Stage.grow fixed h source ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ code.even.2.2 x10
      x11 x12 full few short fun v array a site keep h1 => ?_
    have keep' : H.Keeps (appendRanges E out cap os) u.mem v.mem :=
      mem ▸ keep.mono fun r own => List.mem_append_left _ own
    have now := h1.appending (item := item) (t := t) (bytes := bytes) fixed (by
      have := source.kept (os := []) (by simp) (by simpa [appendRanges, spots] using keep)
      exact ⟨this.1, this.2.1⟩)
    rw [List.length_append, List.length_singleton] at now
    obtain ⟨y, path, memY, fin⟩ := code.after v.regs v.mem _ _ now (hold.back site)
      (regs.back site fun v mem => code.kept v (by simp [mem]))
    rw [← site.pc] at path
    exact .code path (next y array _ a fin (memY ▸ keep') (memY ▸ h1))

end BtcLean.Impl.ISA.RV64.CoreEval
