import BtcLean.Impl.ISA.RV64.DeletionScan

/-!
  # The result of RV64 findAndDelete

  Without a removal the routine returns the original script slice. After a
  removal it appends the bytes after the last boundary and returns the buffer.

  Checked claims:
  * The returned slice holds exactly the script with every occurrence of the
    pattern at an opcode boundary removed.
  * The caller's stack pointer and goroutine are restored and only the
    ranges of the loop have changed.
-/

namespace BtcLean.Impl.ISA.RV64.Deletion

open BtcLean.Script (findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend (scriptChunk)

/-- The caller's view after the return, for a result with these bytes. A
result as long as the script is the script slice itself. -/
structure Deleted (c : Site) (code result : List UInt8) (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The frame is released. -/
  stack : t.regs 2 = c.sp + 120
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- Only the ranges of the loop changed. -/
  writes : Changes (c.writes code.length) m t.mem
  /-- The result pointer. -/
  ptr : t.regs 10 = if result.length = code.length then c.src else c.dst
  /-- The result length. -/
  len : t.regs 11 = word result.length
  /-- The result capacity. -/
  cap : t.regs 12 = word (if result.length = code.length then c.cap else code.length)
  /-- The result bytes. -/
  bytes : Stored (t.regs 10) result t.mem
  /-- The result is not longer than the script. -/
  short : result.length ≤ code.length

variable {p : Permissions} {lib : Library} {c : Site} {code pattern out : List UInt8}
  {m : Memory} {s : State} {pos cut : Nat} {changed : Bool}

/-- Without a removal the script slice is returned. -/
theorem Ending.kept (done : Ending c code pattern m pos out false s)
    (fits : Fits p c code.length pattern.length) (held : Held c.toCall code pattern m) :
    Returns p s (Deleted c code (findAndDelete code pattern) m) := by
  have now := held.after fits done.writes
  have same := done.plan.kept done.miss done.stop
  have back := resultReturn (r := s.regs) (changed := false) now.main (main_code fits) fits.slots
    fits.aligned done.stack now.link fits.even now.srcSlot now.sizeSlot now.capSlot
  have site : s.pc = btcdRV64FindAndDeleteBase + 444 := done.pc
  change RunToRet (some p) ⟨btcdRV64FindAndDeleteBase + 444, _, _⟩ _ at back
  rw [← site] at back
  obtain ⟨u, t, path, ret, step, pc, mem, sp, g, ptr, len, cap⟩ := back
  refine ⟨u, t, path, ret, step, ?_⟩
  rw [same]
  exact {
    pc := pc
    stack := sp
    thread := g.trans done.thread
    writes := by rw [mem]; exact done.writes
    ptr := by rw [ite_eq_left rfl]; exact ptr
    len := len
    cap := by rw [ite_eq_left rfl]; exact cap
    bytes := by rw [mem, ptr]; exact now.script
    short := le_rfl }

/-- After a removal the completed buffer is returned. -/
theorem Ending.removed (done : Ending c code pattern m pos out true s) (moves : Moves p lib)
    (fits : Fits p c code.length pattern.length) (held : Held c.toCall code pattern m) :
    Served p lib (Deleted c code (findAndDelete code pattern) m) s := by
  have now := held.after fits done.writes
  have order := done.plan.order
  have room := done.plan.room
  have whole := done.plan.last done.miss done.stop
  have shorter := done.plan.shorter done.miss done.stop
  have length := Spend.scriptChunk_length (cut := pos) (le_refl code.length)
  have rest : scriptChunk code pos code.length = code.drop pos := by
    rw [scriptChunk, List.take_length]
  have start := suffixCall (r := s.regs) now.main (main_code fits) (main_safe fits) fits.frame
    fits.slots fits.aligned done.stack now.srcSlot now.sizeSlot now.capSlot done.saved.cursor
    done.saved.rest done.saved.len done.saved.room done.saved.dst order.2 fits.room.1
    fits.room.2 room
  have site : s.pc = btcdRV64FindAndDeleteBase + 336 := done.pc
  rw [← site] at start
  refine Served.block start fun w ⟨pc, link, sp, g, dst, src, size, mem⟩ => ?_
  have spill : Changes [(c.sp + 8, 112)] s.mem w.mem := by rw [mem]; exact resultSaved_changes
  have ready := now.after fits (spill.mono locals_in)
  have stored := done.stored.locals fits (room.trans order.2) spill
  refine append moves fits ready stored pc link (by decide) dst src size room order.2 le_rfl
    fun t back stack thread writes data => ?_
  have later := ready.after fits (writes.mono output_in)
  obtain ⟨head, len, cap⟩ := resultSaved_slots (m := s.mem) (sp := c.sp) (dst := c.dst)
    (size := code.length) (len := out.length + (code.length - pos))
  rw [← mem] at head len cap
  have final := resultReturn (r := t.regs) (changed := true) later.main (main_code fits)
    fits.slots fits.aligned (stack.trans sp) later.link fits.even
    ((writes.read (fits.outside 112 8 (by decide))).trans head)
    ((writes.read (fits.outside 88 8 (by decide))).trans len)
    ((writes.read (fits.outside 96 8 (by decide))).trans cap)
  change RunToRet (some p) ⟨btcdRV64FindAndDeleteBase + 428, _, _⟩ _ at final
  rw [← back] at final
  obtain ⟨u, v, path, _, step, pc', mem', sp', g', ptr', len', cap'⟩ := final
  refine .code (path.tail step) (.done ?_)
  have total : out.length + (code.length - pos) = (findAndDelete code pattern).length := by
    rw [← whole, List.length_append, List.length_drop]
  exact {
    pc := pc'
    stack := sp'
    thread := g'.trans (thread.trans (g.trans done.thread))
    writes := by
      rw [mem']
      exact done.writes.trans ((spill.mono locals_in).trans (writes.mono output_in))
    ptr := by rw [ite_eq_right shorter.ne]; exact ptr'
    len := by rw [← total]; exact len'
    cap := by rw [ite_eq_right shorter.ne]; exact cap'
    bytes := by rw [mem', ptr', ← whole, ← rest]; exact data
    short := shorter.le }

/-- From the loop start, every run returns the script without the
occurrences of the pattern. -/
theorem Head.returned (head : Head c code pattern m 0 0 [] false s) (moves : Moves p lib)
    (fits : Fits p c code.length pattern.length) (held : Held c.toCall code pattern m) :
    Served p lib (Deleted c code (findAndDelete code pattern) m) s := by
  refine (head.scan moves fits held).bind fun t ⟨last, data, flag, done⟩ => ?_
  cases flag with
  | true => exact done.removed moves fits held
  | false =>
    obtain ⟨u, v, path, _, step, result⟩ := done.kept fits held
    exact .code (path.tail step) (.done result)

end BtcLean.Impl.ISA.RV64.Deletion
