import BtcLean.Impl.ISA.RV64.DeletionLoop

/-!
  # The whole RV64 removal loop

  Each iteration moves to a later opcode boundary. The loop therefore ends
  after finitely many checked steps and byte moves.

  Checked claims:
  * The call of the opcode reader writes only its link and one local word.
  * From the loop head, every run reaches the end of the loop with the
    removal invariant at the last boundary.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (opEndAny opEndStart opEndSaved)
open BtcLean.Impl.ISA.Spend (scriptChunk nextCursor nextCursor_bounds cursorWord)

variable {p : Permissions} {lib : Library} {c : Site} {code pattern out : List UInt8}
  {m heap : Memory} {s : State} {r : Nat → Word} {pos cut size len : Nat} {changed : Bool}

/-- The opcode reader saves the link below the frame and the script pointer
in the first local word. -/
theorem opEnd_changes : Changes [(c.sp - 8, 8), (c.sp + 8, 8)] m (opEndSaved m (c.sp - 8) r) := by
  unfold opEndSaved
  refine (Changes.store (base := c.sp - 8) (size := 8) (off := 0) (by simp) (by decide) rfl
    _ _).trans (Changes.store (base := c.sp + 8) (size := 8) (off := 0) (by simp) (by decide) ?_
    _ _)
  change c.sp - 8 + (8 + 8) = c.sp + 8 + 0
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact (BitVec.add_zero _).symm

private theorem low_clear (off n : Nat) (h : 16 ≤ off ∧ off + n ≤ 168) :
    Clear [(c.sp - 8, 8), (c.sp + 8, 8)] (c.sp + BitVec.ofNat 64 off) n := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  have bound := c.sp.isLt
  rcases mem with rfl | rfl <;> intro i lt <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat] <;>
    omega

/-- The two words of the opcode reader are not among the locals in use. -/
theorem Locals.opEnd (h : Locals c.sp c.dst size pos len changed m)
    (writes : Changes [(c.sp - 8, 8), (c.sp + 8, 8)] m heap) :
    Locals c.sp c.dst size pos len changed heap where
  len := (writes.read (low_clear 56 8 (by decide))).trans h.len
  room := (writes.read (low_clear 64 8 (by decide))).trans h.room
  dst := (writes.read (low_clear 104 8 (by decide))).trans h.dst
  flag := (writes.read (low_clear 55 1 (by decide))).trans h.flag
  cursor := (writes.read (low_clear 72 8 (by decide))).trans h.cursor
  rest := (writes.read (low_clear 96 8 (by decide))).trans h.rest

/-- Both words lie in the ranges that the loop writes. -/
theorem opEnd_writes {n : Nat} (h : Changes [(c.sp - 8, 8), (c.sp + 8, 8)] m heap) :
    Changes (c.writes n) m heap := by
  intro x gap
  refine h x fun r mem => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact gap _ (by simp [Site.writes])
  exact le_trans (by decide : 8 ≤ 112) (gap (c.sp + 8, 112) (by simp [Site.writes]))

/-- Neither word lies in the output buffer. -/
theorem opEnd_output {width : Nat} (fits : Fits p c size width) :
    Clear [(c.sp - 8, 8), (c.sp + 8, 8)] c.dst size := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simpa using fits.buffer.flip.storeField 0 8 (by decide)
  have upper := fits.buffer.flip.storeField 16 8 (by decide)
  rwa [show c.sp - 8 + BitVec.ofNat 64 16 = c.sp + 8 by
    rw [show BitVec.ofNat 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc]
    exact congrArg (· + 8#64) (BitVec.sub_add_cancel _ 8)] at upper

/-- The opcode step ends at the loop head, or before the result. -/
theorem Reading.next (read : Reading c code pattern m pos out changed s)
    (fits : Fits p c code.length pattern.length) (held : Held c.toCall code pattern m) :
    CheckedArrives p s fun t =>
      (∃ next, pos < next ∧ Head c code pattern m next pos out changed t) ∨
      Ending c code pattern m pos out changed t := by
  have now := held.after fits read.writes
  have order := read.plan.order
  have small := fits.small.1
  obtain ⟨w, path, pc, link, sp, g, src, size, cursor, mem⟩ :=
    nextCall (r := s.regs) now.main (main_code fits) fits.slots fits.aligned read.stack
      read.sizeAt read.posAt now.srcSlot
  rw [← read.pc] at path
  have text := fits.code (btcdRV64ScriptOpEndBase, btcdRV64ScriptOpEnd) (by simp [texts])
  have low : Span p.writable (c.sp - 8) 24 := by simpa using fits.write.field 0 24 (by decide)
  have even : (c.sp - 8).toNat % 8 = 0 := by
    have bound := c.sp.isLt
    have aligned := fits.aligned
    simp only [BitVec.toNat_sub, BitVec.reduceToNat]
    omega
  have base : c.sp - 8 + 8 = c.sp := BitVec.sub_add_cancel _ _
  have thread : w.regs 27 = c.thread := g.trans read.thread
  obtain ⟨u, enter, site, top, thr, left, total, at_, saves⟩ :=
    opEndStart (m := w.mem) (r := w.regs) (sp := c.sp - 8)
      (by
        rw [mem]
        exact now.loaded (btcdRV64ScriptOpEndBase, btcdRV64ScriptOpEnd) (by simp [texts]))
      text (codeApart low text.2) low even (sp.trans base.symm)
      (by rw [thread]; exact fits.guard) (by rw [thread, sp, mem]; exact now.guard)
  rw [← pc] at enter
  have changes : Changes [(c.sp - 8, 8), (c.sp + 8, 8)] s.mem u.mem := by
    rw [saves, ← mem]
    exact opEnd_changes
  have inner : Changes (c.writes code.length) s.mem u.mem := opEnd_writes changes
  have later := now.after fits inner
  have back : readLE u.mem (c.sp - 8) 8 = btcdRV64FindAndDeleteBase + 324 := by
    rw [saves, opEndSaved, ← link]
    change readLE (storeLE 8 (storeLE 8 w.mem (c.sp - 8 + 0#64) (w.regs 1)) (c.sp - 8 + 16#64)
      (w.regs 10)) (c.sp - 8) 8 = _
    have front := DisjointRead.read_field (storeLE 8 w.mem (c.sp - 8 + 0#64) (w.regs 1))
      (c.sp - 8) 16#64 0#64 (w.regs 10) 8 8 (by decide)
    rw [Scan.read_eight, BitVec.add_zero] at front
    rw [BitVec.add_zero]
    exact front
  obtain ⟨before, t, steps, _, ret, home, same, top', thr', answer⟩ :=
    opEndAny (m := u.mem) (r := u.regs)
      (later.loaded (btcdRV64ScriptOpEndBase, btcdRV64ScriptOpEnd) (by simp [texts])) text
      ⟨even, by simpa using fits.read.field 0 8 (by decide)⟩ top back (left.trans src)
      (total.trans size) (at_.trans cursor) later.script fits.script order.2 small
  rw [← site] at steps
  have done : CheckedTrace p s t := path.trans (enter.trans (steps.tail ret))
  have saved := read.saved.opEnd changes
  rw [← same] at saved later
  have stack : t.regs 2 = c.sp := top'.trans base
  have run : Running c code.length out m t :=
    { writes := by rw [same]; exact read.writes.trans inner
      stack := stack
      thread := thr'.trans (thr.trans thread)
      stored := by
        rw [same]
        intro i hi
        have lt := hi.trans_le (read.plan.room.trans order.2)
        exact (changes.byte (opEnd_output fits) lt).trans (read.stored i hi) }
  cases step : nextCursor code pos with
  | some next =>
    rw [step] at answer
    have bounds := nextCursor_bounds step
    obtain ⟨v, last, at', sp', g', posAt, cutAt, roomAt, lenAt, flagAt, dstAt, mem'⟩ :=
      nextFound (r := t.regs) later.main (main_code fits) fits.slots fits.aligned stack answer
        (by omega) saved.cursor saved.room saved.len saved.dst saved.flag
    rw [← home] at last
    exact ⟨v, done.trans last, .inl ⟨next, bounds.1, {
      writes := by rw [mem']; exact run.writes
      stack := sp'
      thread := g'.trans run.thread
      stored := by rw [mem']; exact run.stored
      plan := read.plan.advance read.miss step
      pc := at'
      posAt := posAt
      cutAt := cutAt
      roomAt := roomAt
      lenAt := lenAt
      flagAt := flagAt
      dstAt := dstAt }⟩⟩
  | none =>
    rw [step] at answer
    obtain ⟨v, last, at', sp', g', mem'⟩ :=
      nextNone (r := t.regs) (changed := changed) later.main (main_code fits) fits.slots
        fits.aligned stack answer saved.flag
    rw [← home] at last
    exact ⟨v, done.trans last, .inr {
      writes := by rw [mem']; exact run.writes
      stack := sp'
      thread := g'.trans run.thread
      stored := by rw [mem']; exact run.stored
      plan := read.plan
      miss := read.miss
      stop := step
      pc := at'
      saved := by rw [mem']; exact saved }⟩

/-- From the loop head, the run ends after the last opcode. -/
theorem Head.scan (head : Head c code pattern m pos cut out changed s) (moves : Moves p lib)
    (fits : Fits p c code.length pattern.length) (held : Held c.toCall code pattern m) :
    Served p lib (fun t => ∃ last data flag, Ending c code pattern m last data flag t) s := by
  induction rest : code.length - pos using Nat.strong_induction_on
    generalizing pos cut out changed s with
  | h n ih =>
  refine (head.copy moves fits held).bind fun t test => ?_
  refine Served.block (test.search fits held) fun u ⟨at_, flag, le, read⟩ => ?_
  refine Served.block (read.next fits held) fun v result => ?_
  rcases result with ⟨next, lt, again⟩ | done
  · have inside := again.plan.order.2
    exact ih _ (by omega) again rfl
  exact .done ⟨at_, _, flag, done⟩

end BtcLean.Impl.ISA.RV64.Deletion
