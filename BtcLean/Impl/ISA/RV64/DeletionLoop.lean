import BtcLean.Impl.ISA.RV64.DeletionState

/-!
  # One iteration of the RV64 removal loop

  An iteration copies the pending bytes, skips every occurrence at the
  boundary and reads the next opcode.

  Checked claims:
  * The runtime comparison is set exactly if the pattern is a prefix of the
    rest of the script.
  * An iteration ends at the loop head with the next boundary, or before the
    result with a script that has no further boundary.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (SameBytes memEqualAny opEndAny opEndStart opEndSaved)
open BtcLean.Impl.ISA.Spend (scriptChunk nextCursor cursorWord)

/-- The place after the last opcode, before the result is built. -/
structure Ending (c : Site) (code pattern : List UInt8) (m : Memory) (pos : Nat)
    (out : List UInt8) (changed : Bool) (s : State) : Prop
    extends Running c code.length out m s where
  /-- The removal invariant. -/
  plan : Spend.Deletion code pattern pos pos out changed
  /-- The pattern does not occur here. -/
  miss : ¬pattern <+: code.drop pos
  /-- No opcode starts here. -/
  stop : nextCursor code pos = none
  /-- The removal flag selects the result. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + (if changed then 336 else 444)
  /-- The words saved by the test. -/
  saved : Locals c.sp c.dst code.length pos out.length changed s.mem

variable {p : Permissions} {lib : Library} {c : Site} {code pattern out : List UInt8}
  {m : Memory} {s : State} {pos cut : Nat} {changed : Bool}

/-- The routine itself is executable. -/
theorem main_code (fits : Fits p c code.length pattern.length) :
    TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size :=
  fits.code (btcdRV64FindAndDeleteBase, btcdRV64FindAndDelete) (by simp [texts])

/-- The routine itself is loaded. -/
theorem Held.main (held : Held c.toCall code pattern m) :
    Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m :=
  held.loaded (btcdRV64FindAndDeleteBase, btcdRV64FindAndDelete) (by simp [texts])

/-- No store to the frame changes the routine. -/
theorem main_safe (fits : Fits p c code.length pattern.length) :
    DisjointRead c.sp 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size :=
  codeApart fits.frame (main_code fits).2

/-- The pattern occurs at the cursor exactly if it fits and all bytes agree. -/
theorem prefix_same (held : Held c.toCall code pattern m)
    (fit : pos + pattern.length ≤ code.length) :
    SameBytes m (c.src + word pos) c.ptr pattern.length ↔ pattern <+: code.drop pos := by
  have value (j : Nat) (hj : j < pattern.length) :
      m (c.src + word pos + word j) = code[pos + j].toBitVec := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    exact held.script (pos + j) (by omega)
  rw [List.prefix_iff_getElem]
  constructor
  · intro same
    refine ⟨by rw [List.length_drop]; omega, fun j hj => ?_⟩
    rw [List.getElem_drop]
    have eq := same j hj
    rw [value j hj, held.push j hj] at eq
    exact (UInt8.toBitVec_inj.mp eq).symm
  rintro ⟨_, all⟩ j hj
  rw [value j hj, held.push j hj, all j hj, List.getElem_drop]

/-- The copy at the loop head reaches the test. -/
theorem Head.copy (head : Head c code pattern m pos cut out changed s) (moves : Moves p lib)
    (fits : Fits p c code.length pattern.length) (held : Held c.toCall code pattern m) :
    Served p lib (Testing c code pattern m pos (out ++ scriptChunk code cut pos) changed) s := by
  have now := held.after fits head.writes
  have order := head.plan.order
  have room := head.plan.room
  have length := Spend.scriptChunk_length (cut := cut) order.2
  have start := copyCall now.main (main_code fits) (main_safe fits) fits.frame fits.slots
    fits.aligned head.stack head.posAt head.cutAt head.roomAt head.lenAt head.flagAt head.dstAt
    now.capSlot now.srcSlot room order.1 order.2 fits.room.1 fits.room.2
  rw [← head.pc] at start
  refine .block start fun w ⟨pc, link, sp, g, dst, src, size, mem⟩ => ?_
  have spill : Changes [(c.sp + 8, 112)] s.mem w.mem := by rw [mem]; exact copySaved_changes
  have ready := now.after fits (spill.mono locals_in)
  have stored := head.stored.locals fits (room.trans (order.1.trans order.2)) spill
  refine append moves fits ready stored pc link (by decide) dst src size room order.1 order.2
    fun t back stack thread writes data => ?_
  have later := ready.after fits (writes.mono output_in)
  obtain ⟨header, posSlot, flagSlot⟩ := copySaved_slots (m := s.mem) (sp := c.sp) (dst := c.dst)
    (size := code.length) (pos := pos) (len := out.length + (pos - cut)) (changed := changed)
  rw [← mem] at header posSlot flagSlot
  have resume := copyReturn (r := t.regs) later.main (main_code fits) fits.slots fits.aligned
    (stack.trans sp) later.widthSlot later.sizeSlot
    ((writes.read (fits.outside 80 8 (by decide))).trans posSlot)
    ((writes.read (fits.outside 55 1 (by decide))).trans flagSlot)
  rw [← back] at resume
  refine .block resume fun u ⟨site, top, thr, width, total, cursor, flag, same⟩ => .done ?_
  exact {
    writes := by
      rw [same]
      exact head.writes.trans ((spill.mono locals_in).trans (writes.mono output_in))
    stack := top
    thread := thr.trans (thread.trans (g.trans head.thread))
    stored := by rw [same]; exact data
    plan := head.plan.copy
    pc := site
    widthAt := width
    sizeAt := total
    posAt := cursor
    flagAt := flag
    header := by
      rw [same, List.length_append, length]
      exact header.output fits writes }

/-- One test reaches the opcode reader, or another test after an occurrence. -/
theorem Testing.once (test : Testing c code pattern m pos out changed s)
    (fits : Fits p c code.length pattern.length) (held : Held c.toCall code pattern m) :
    CheckedArrives p s fun t =>
      Reading c code pattern m pos out changed t ∨
      Testing c code pattern m (pos + pattern.length) out true t := by
  have now := held.after fits test.writes
  have order := test.plan.order
  have room := test.plan.room
  have some : pattern ≠ [] := List.length_pos_iff.mp fits.positive
  obtain ⟨u, path, pc, sp, g, width, size, cursor, mem⟩ :=
    testLength now.main (main_code fits) (main_safe fits) fits.frame fits.aligned test.stack
      test.widthAt test.sizeAt test.posAt test.flagAt order.2 fits.small.1 fits.small.2
  rw [← test.pc] at path
  have spill : Changes [(c.sp + 8, 112)] s.mem u.mem := by rw [mem]; exact testSaved_changes
  have writes := test.writes.trans (spill.mono locals_in)
  have later := held.after fits writes
  have stored := test.stored.locals fits (room.trans order.2) spill
  have saved : Locals c.sp c.dst code.length pos out.length changed u.mem := by
    rw [mem]; exact test.header.test
  by_cases fit : pos + pattern.length ≤ code.length
  swap
  · rw [ite_eq_right fit] at pc
    exact ⟨u, path, .inl {
      writes := writes
      stack := sp
      thread := g.trans test.thread
      stored := stored
      plan := test.plan
      miss := fun hit => fit (by
        have le := hit.length_le
        rw [List.length_drop] at le
        have wide := fits.positive
        omega)
      pc := pc
      sizeAt := size
      posAt := cursor
      saved := saved }⟩
  rw [ite_eq_left fit] at pc
  obtain ⟨v, call, entry, link, top, thr, left, right, count, same⟩ :=
    testCall (r := u.regs) later.main (main_code fits)
      (later.loaded (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
        (by simp [texts]))
      (fits.code (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
        (by simp [texts]))
      fits.slots fits.aligned sp width cursor later.srcSlot later.capSlot later.ptrSlot
      fits.positive (fit.trans fits.room.1) fits.room.2
  rw [← pc] at call
  obtain ⟨before, w, steps, _, ret, back, stack, thread, heap, flag, equal⟩ :=
    memEqualAny (m := v.mem) (r := v.regs)
      (by
        rw [same]
        exact later.loaded (btcdRV64MemEqualBase, btcdRV64MemEqual) (by simp [texts]))
      (fits.code (btcdRV64MemEqualBase, btcdRV64MemEqual) (by simp [texts])) fits.small.2
      (fits.script.field pos _ fit) fits.pattern fits.flag (by rw [same]; exact later.flag)
      left right count (by rw [link]; decide)
  rw [← entry] at steps
  have still : w.mem = u.mem := heap.trans same
  have final : Held c.toCall code pattern w.mem := still ▸ later
  rw [same, prefix_same later fit] at equal
  obtain ⟨t, last, sp', g', mem', total, answer⟩ :=
    testResult (r := w.regs) final.main (main_code fits) fits.slots fits.aligned
      (stack.trans top) final.widthSlot final.sizeSlot (by rw [still]; exact saved.cursor) flag
  rw [← link, ← back] at last
  have run : Running c code.length out m t :=
    { writes := by rw [mem', still]; exact writes
      stack := sp'
      thread := g'.trans (thread.trans (thr.trans (g.trans test.thread)))
      stored := by rw [mem', still]; exact stored }
  refine ⟨t, path.trans (call.trans ((steps.tail ret).trans last)), ?_⟩
  rcases answer with ⟨no, site, stay⟩ | ⟨yes, site, wide, next, set⟩
  · exact .inl { run with
      plan := test.plan
      miss := fun hit => absurd (no.symm.trans (equal.mpr hit)) (by decide)
      pc := site
      sizeAt := total
      posAt := stay
      saved := by rw [mem', still]; exact saved }
  exact .inr { run with
    plan := test.plan.hit some (equal.mp yes)
    pc := site
    widthAt := wide
    sizeAt := total
    posAt := next
    flagAt := set
    header := by rw [mem', still]; exact saved.toHeader }

/-- The tests end at the first boundary without an occurrence. -/
theorem Testing.search (test : Testing c code pattern m pos out changed s)
    (fits : Fits p c code.length pattern.length) (held : Held c.toCall code pattern m) :
    CheckedArrives p s fun t =>
      ∃ next flag, pos ≤ next ∧ Reading c code pattern m next out flag t := by
  induction rest : code.length - pos using Nat.strong_induction_on
    generalizing pos changed s with
  | h n ih =>
  obtain ⟨t, path, read | again⟩ := test.once fits held
  · exact ⟨t, path, pos, changed, le_rfl, read⟩
  have wide := fits.positive
  have inside := again.plan.order.2
  obtain ⟨u, more, next, flag, le, read⟩ := ih _ (by omega) again rfl
  exact ⟨u, path.trans more, next, flag, by omega, read⟩

end BtcLean.Impl.ISA.RV64.Deletion
