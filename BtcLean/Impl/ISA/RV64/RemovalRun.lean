import BtcLean.Impl.ISA.RV64.RemovalSlots

/-!
  # The whole RV64 call of removeSignature

  Checked claims:
  * Every run from the entry returns the script without the pushes of the
    signature, as the Script rule says. The script and the signature are
    arbitrary up to the element limit.
  * The result is the script itself or a new buffer. It stays in place while
    the caller goes on.
  * The caller's own link slot keeps its value.
-/

namespace BtcLean.Impl.ISA.RV64.Removal

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {code sig : List UInt8}
  {m heap : Memory} {x sp src len cap back : Word} {r : Nat → Word} {s t : State} {cost : Nat}

/-- The state before the deletion. -/
structure Encoded (p : Permissions) (H : GoHeap) (c : Call) (code sig : List UInt8) (m : Memory)
    (t : State) : Prop where
  /-- Execution is after the first call. -/
  pc : t.pc = btcdRV64RemoveSignatureBase + 68
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The length of the push. -/
  len : t.regs 11 = word (pushEncoding sig).length
  /-- The push. -/
  pattern : Pattern p H c sig (t.regs 10) t.mem
  /-- The saved words. -/
  slots : Slots c code.length t.mem
  /-- Only the stack area changed, and one buffer was taken from the heap. -/
  step : c.area.Step H (H.charge (pushEncoding sig).length) m t.mem
  /-- The slot of the caller's own link is unchanged. -/
  link : ∀ i < 8, t.mem (c.sp + word (56 + i)) = m (c.sp + word (56 + i))

private theorem main_text : (btcdRV64RemoveSignatureBase, btcdRV64RemoveSignature) ∈ texts :=
  .head _

/-- From the entry to the return of pushEncoding. -/
theorem Entry.encode (entry : Entry c code sig s) (env : Env p H c code sig s.mem)
    (frame : Frame p H c code.length sig.length)
    (room : H.charge (pushEncoding sig).length ≤ H.room s.mem) (moves : Moves p lib)
    (alloc : Allocates p lib H) : Served p lib (Encoded p H c code sig s.mem) s := by
  have held := frame.held
  have deep : H.floor + 128 ≤ c.sp.toNat := held.deep
  have text := frame.code _ main_text
  have write : Span p.writable c.sp 96 := held.base held.write
  have bound := env.bound
  have top := write.1
  obtain ⟨u, path, upc, link, usp, ug, u10, u11, _, umem⟩ :=
    removeEncode (r := s.regs) (env.loaded _ main_text).2 text
      (Deletion.codeApart write text.2) write frame.aligned entry.stack
      (by rw [entry.thread]; exact ⟨frame.guard, env.guard.mono fun _ h => h.read⟩)
      (by
        rw [entry.thread, entry.stack, BitVec.toNat_add]
        simp only [BitVec.reduceToNat]
        omega)
  rw [← entry.pc] at path
  refine .code path ?_
  obtain ⟨step, spare⟩ := saved_step (m := s.mem) (r := s.regs) frame
  rw [← umem] at step spare
  have here := env.after frame step
  have ready := here.push frame upc link usp (ug.trans entry.thread)
    ⟨u10.trans entry.needle.1, u11.trans entry.needle.2⟩
    (by have := step.grown.room; omega)
  refine (Push.pushEncoding_run ready moves alloc).mono fun t reply => ?_
  have kept {y : Word} (safe : H.Safe c.sp u.mem y) (off : c.push.Spared y) :
      t.mem y = u.mem y := reply.kept y (held.safe safe (by change 88 ≤ 128; decide)) off
  have quiet : c.Quiet u.mem t.mem := fun i hi off =>
    kept (here.used.area.2 i hi) (quiet_byte (x := 0) hi off (by omega) (by omega)).1
  have next : c.area.Step H (H.charge (pushEncoding sig).length) u.mem t.mem :=
    ⟨reply.grown, fun y safe off => kept safe (Push.Call.outer (held.off_low off
      (by change 88 ≤ 128; decide) (by change 112 ≤ 88 + 96; decide)))⟩
  exact {
    pc := reply.pc
    stack := reply.stack.trans (BitVec.sub_add_cancel _ _)
    thread := reply.thread
    len := reply.size.1
    pattern := {
      read := reply.read
      away := ⟨reply.read.1, fun i hi => here.used.free_off held (reply.fresh i hi)⟩
      safe := ⟨reply.read.1, fun i hi =>
        GoHeap.fresh_safe here.used.whole (reply.fresh i hi) (reply.live i hi)⟩
      bytes := reply.bytes }
    slots := by
      have slots := entry.slots
      rw [← umem] at slots
      exact slots.after quiet
    step := by simpa using step.trans next
    link := fun i hi => (quiet _ (by omega) (by omega)).trans (spare i hi) }

/-- From the push to the return. -/
theorem Encoded.finish (at_ : Encoded p H c code sig m t) (env : Env p H c code sig m)
    (frame : Frame p H c code.length sig.length) (room : callCost H code sig ≤ H.room m)
    (moves : Moves p lib) (alloc : Allocates p lib H) :
    Served p lib (Answer p H c code (findAndDelete code (pushEncoding sig))
      (callCost H code sig) m) t := by
  have held := frame.held
  have deep : H.floor + 128 ≤ c.sp.toNat := held.deep
  have text := frame.code _ main_text
  have read : Span p.readable c.sp 96 := held.base held.read
  have top := read.1
  have here := env.after frame at_.step
  unfold callCost at room
  have call := callFind (r := t.regs) (here.loaded _ main_text).2 text read frame.aligned
    at_.stack at_.slots.src at_.slots.len at_.slots.cap
  rw [← at_.pc] at call
  refine Served.block call fun u ⟨upc, link, usp, ug, u10, u11, u12, u13, u14, umem⟩ => ?_
  have env' := here
  have pattern := at_.pattern
  rw [← umem] at env' pattern
  refine Served.bind (Deletion.findAndDelete_run
    (env'.find_entry frame pattern upc link usp (ug.trans at_.thread) ⟨u10, u11, u12⟩
      ⟨u13, u14.trans at_.len⟩)
    (env'.find_frame frame pattern) (env'.find_owned frame pattern (by
      have := at_.step.grown.room
      rw [umem]
      omega)) moves alloc) fun v done => ?_
  have kept {y : Word} (safe : H.Safe c.sp u.mem y) (off : Deletion.Spared (c.find (t.regs 10)) y) :
      v.mem y = u.mem y := done.kept y (held.safe safe (by change 120 ≤ 128; decide)) off
  have quiet : c.Quiet u.mem v.mem := fun i hi off =>
    kept (env'.used.area.2 i hi) (quiet_byte hi off (by omega) (by omega)).2
  have next : c.area.Step H (H.charge code.length) u.mem v.mem :=
    ⟨done.grown, fun y safe off => kept safe (.outer (by
      change 176 ≤ (y - (c.sp - word 120 - 8)).toNat
      rw [show c.sp - word 120 - 8 = c.sp - word 128 by rw [BitVec.sub_sub]; rfl]
      exact held.off_low off (Nat.le_refl _) (by change 176 ≤ 128 + 96; decide)))⟩
  have last := env'.after frame next
  have slots := at_.slots
  rw [← umem] at slots
  have slots := slots.after quiet
  have vsp : v.regs 2 = c.sp := done.stack.trans (BitVec.sub_add_cancel _ _)
  have ret := leave (r := v.regs) (last.loaded _ main_text).2 text read frame.aligned vsp
    slots.link frame.even
  rw [← show v.pc = btcdRV64RemoveSignatureBase + 84 from done.pc] at ret
  obtain ⟨_, w, path, _, jump, wpc, wmem, wsp, wg, w10, w11, w12⟩ := ret
  refine .code (path.tail jump) (.done ?_)
  have room := frame.room
  exact {
    pc := wpc
    stack := wsp
    thread := wg.trans done.thread
    short := done.short
    len := w11.trans done.len
    bytes := by rw [w10, wmem]; exact done.bytes
    room := by
      rw [w12]
      rcases Nat.lt_or_eq_of_le done.short with lt | eq
      · exact ⟨code.length, (done.fresh lt).1, done.short, by omega⟩
      exact ⟨c.cap, (done.same eq).2, by omega, room.2⟩
    own := by
      rw [w10, wmem]
      rcases Nat.lt_or_eq_of_le done.short with lt | eq
      · obtain ⟨_, inner, _, fresh⟩ := done.fresh lt
        refine ⟨by have := inner.1; have := done.short; omega, fun i hi => ?_⟩
        obtain ⟨free, used⟩ := fresh i (hi.trans lt)
        exact ⟨inner.2 i (hi.trans lt), env'.used.free_off held free,
          GoHeap.fresh_safe env'.used.whole free used⟩
      rw [(done.same eq).1, eq]
      exact last.script
    origin := by
      rw [w10]
      rcases Nat.lt_or_eq_of_le done.short with lt | eq
      · obtain ⟨_, _, _, fresh⟩ := done.fresh lt
        exact .inr fun i hi used => (fresh i (hi.trans lt)).1 (by
          rw [umem]
          exact at_.step.grown.live _ used)
      exact .inl (done.same eq).1
    step := by
      rw [wmem]
      exact at_.step.trans (umem ▸ next)
    link := fun i hi => by
      rw [wmem]
      refine (quiet _ (by omega) (by omega)).trans ?_
      rw [umem]
      exact at_.link i hi }

/-- Every run from the entry returns the script without the pushes of the
signature. -/
theorem removeSignature_run (entry : Entry c code sig s) (env : Env p H c code sig s.mem)
    (frame : Frame p H c code.length sig.length) (room : callCost H code sig ≤ H.room s.mem)
    (moves : Moves p lib) (alloc : Allocates p lib H) :
    Served p lib (Answer p H c code (findAndDelete code (pushEncoding sig))
      (callCost H code sig) s.mem) s :=
  (entry.encode env frame (by unfold callCost at room; omega) moves alloc).bind
    fun _ at_ => at_.finish env frame room moves alloc

end BtcLean.Impl.ISA.RV64.Removal
