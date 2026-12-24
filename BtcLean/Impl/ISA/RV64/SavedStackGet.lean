import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.GoTable
import BtcLean.Impl.ISA.RV64.SavedStackRun

/-!
  # btcd's getStack with the Go allocator on RV64

  This joins the two parts of getStack over the contract of the Go allocation.
  The instructions of the allocator stay outside the proof.

  Checked claims:
  * Every run of getStack returns a new array with the headers of the stack.
  * Apart from the new array and the unused stack, the memory in use is
    unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {g st data : Word}
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {n : Nat} {post : State → Prop}

/-- The return of getStack to a caller whose stack area is `a`. -/
structure Got (p : Permissions) (H : GoHeap) (a : StackArea) (g ra data : Word) (n : Nat)
    (m : Memory) (t : State) : Prop where
  /-- The caller continues. -/
  pc : t.pc = ra
  /-- Its stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The length and the capacity of the new slice. -/
  size : t.regs 11 = word n ∧ t.regs 12 = word n
  /-- The array can be read and is aligned. -/
  read : Span p.readable (t.regs 10) (24 * n) ∧ (t.regs 10).toNat % 8 = 0
  /-- The array was free. -/
  fresh : ∀ i, i < 24 * n → ¬H.live m (t.regs 10 + word i)
  /-- It is now in use. -/
  live : ∀ i, i < 24 * n → H.live t.mem (t.regs 10 + word i)
  /-- All other memory in use is unchanged. -/
  step : StackArea.Step H a (H.charge (24 * n)) m t.mem
  /-- The array holds the headers. -/
  copied : ∀ j, j < n → ∀ x ∈ [(0 : Word), 8, 16],
    readLE t.mem (t.regs 10 + word (24 * j) + x) 8 = readLE m (data + word (24 * j) + x) 8

/-- Steps inside the area and in free memory keep the frame of the routine. -/
theorem GoFrame.stepped {start heap : Memory} {spent : Nat} (f : GoFrame p H a g I start m)
    (h : StackArea.Step H a spent m heap) : GoFrame p H a g I start heap :=
  { f with
    used := ⟨⟨f.used.area.1, fun i hi => (f.used.area.2 i hi).grown h.grown⟩,
      fun x low high => h.grown.live x (f.used.whole x low high)⟩
    same := fun x mem => (h.kept x (f.safe x mem) (f.off x mem)).trans (f.same x mem)
    safe := fun x mem => (f.safe x mem).grown h.grown }

/-- Writes to a range of the area below the caller's frame are steps of the
area. -/
theorem stepFramed {heap : Memory} {k size : Nat} (held : StackArea.Held p H a)
    (h : Framed m heap (a.sp - word k) size) (deep : k ≤ a.depth) (fits : size ≤ k + a.top) :
    StackArea.Step H a 0 m heap :=
  .stack held fun x off => Changes.framed h (List.mem_singleton_self _) x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact held.off_low off deep fits

/-- The first bytes of a range. -/
theorem front {P : Word → Prop} {b : Word} {k size : Nat} (span : Span P b size) (le : k ≤ size) :
    Span P b k :=
  ⟨by have := span.1; omega, fun i hi => span.2 i (by omega)⟩

/-- Every run of getStack returns a copy of the headers of the stack at
`st`. -/
theorem getStack_run (alloc : MakesTables p lib H) (f : GoFrame p H a g I m m)
    (deep : 40 ≤ a.depth) (slots : 16 ≤ a.top)
    (code : Linked p I m (btcdRV64GetStackBase, btcdRV64GetStack))
    (jump : Linked p I m (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline))
    (body : Linked p I m (btcdRV64MakeSliceBase, btcdRV64MakeSlice))
    (desc : Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
      Span I btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
      Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType m)
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (record : Span I st 24 ∧ Span p.readable st 24 ∧ st.toNat % 8 = 0)
    (fields : readLE m st 8 = data ∧ readLE m (st + 8) 8 = word n) (few : n < 2 ^ 31)
    (source : Span I data (24 * n) ∧ Span p.readable data (24 * n) ∧ data.toNat % 8 = 0)
    (stack : r 2 = a.sp) (thread : r 27 = g) (arg : r 10 = st) (even : r 1 &&& ~~~1 = r 1)
    (room : H.charge (24 * n) ≤ H.room m)
    (next : ∀ t, Got p H a g (r 1) data n m t → Served p lib post t) :
    Served p lib post ⟨btcdRV64GetStackBase, r, m⟩ := by
  have held := f.held
  have low := held.deep
  have top : a.sp = a.sp - word 40 + 40 := (BitVec.sub_add_cancel _ _).symm
  have base : (a.sp - word 40).toNat = a.sp.toNat - 40 := StackArea.below_nat (by omega)
  have write := held.low (k := 40) (n := 56) held.write deep (by omega)
  have read := held.low (k := 40) (n := 56) held.read deep (by omega)
  have align : (a.sp - word 40).toNat % 8 = 0 := by have := f.aligned; omega
  have apart {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (a.sp - word 40) 56 b k :=
    fun i hi => held.off_low (f.off _ (span.2 i hi)) deep (by omega)
  refine Served.block (request (n := n) (code.2.2) code.1 (apart code.2.1) jump.2.2 jump.1
    (apart jump.2.1) write align (stack.trans top) (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by rw [thread, ← top]; have := f.bound; omega) arg
    (Spend.rvSlot record.2.1 record.2.2 (by decide) (by decide) (by decide)) fields.2
    (apart (record.1.field 8 8 (by decide))) few) fun s ask => ?_
  have step0 := stepFramed held ask.saved.frame deep (by omega)
  have f0 := GoFrame.stepped f step0
  rw [thread] at ask
  have call : TableCall p ⟨btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType, 24⟩ n s :=
    ⟨ask.pc, body.now f0, by rw [ask.link]; decide, by simp [elements],
      ⟨ask.elem, f0.mapped desc.2.1 desc.2.2⟩, desc.1, ask.size.1, ask.size.2, by omega⟩
  have enough : H.charge (24 * n) ≤ H.room s.mem := room.trans (by simpa using step0.grown.room)
  refine .call (alloc.ready _ _ _ call enough) (alloc.some _ _ _ call enough) fun u answer => ?_
  obtain ⟨reply, lined⟩ := alloc.effect _ _ _ _ call answer
  dsimp only at reply
  have step1 : StackArea.Step H a (H.charge (24 * n)) s.mem u.mem := ⟨reply.grown,
    fun x safe _ => reply.kept x (by rw [ask.stack]; exact held.safe safe deep)⟩
  have f1 := GoFrame.stepped f0 step1
  have clear {b : Word} {k : Nat} (span : Span I b k) :
      DisjointRead (u.regs 10) (24 * n) b k :=
    GoHeap.free_apart reply.fresh (span.mono fun x mem => (f0.safe x mem).live)
  have frame := (f0.callee (k := 40) (d := 0) (top := 56) (by omega) (by omega) rfl).used.area
  have live := frame.mono fun x safe => GoHeap.Safe.live safe
  have own (off : Nat) (fits : off + 8 ≤ 56) :
      readLE u.mem (a.sp - word 40 + word off) 8 = readLE s.mem (a.sp - word 40 + word off) 8 :=
    Taproot.read_kept (fun x safe => reply.kept x (by rw [ask.stack]; exact safe))
      (frame.field off 8 fits)
  have first : readLE u.mem (a.sp - word 40) 8 = r 1 := by
    have h := own 0 (by decide)
    simp only [word, BitVec.add_zero] at h
    exact h.trans ask.saved.link
  have fields1 : readLE u.mem st 8 = data ∧ readLE u.mem (st + 8) 8 = word n :=
    ⟨(f1.read (front record.1 (by decide))).trans fields.1,
      (f1.read (record.1.field 8 8 (by decide))).trans fields.2⟩
  have reads0 : DataAccess p.readable st 8 := by
    simpa using Spend.rvSlot (off := 0) record.2.1 record.2.2 (by decide) (by decide) (by decide)
  have run := resume (q := u.regs 10) (data := data) (n := n) (code.now f1) code.1 read align
    (reply.stack.trans ask.stack) rfl first even ((own 32 (by decide)).trans ask.saved.count)
    ((own 48 (by decide)).trans ask.saved.arg) few
    ⟨reads0, Spend.rvSlot record.2.1 record.2.2 (by decide) (by decide) (by decide)⟩ fields1
    barrier.2.1 ((f1.read barrier.1).trans barrier.2.2) source.2.1 source.2.2 reply.write lined
    (clear code.2.1) (clear barrier.1)
    ⟨clear (front record.1 (by decide)), clear (record.1.field 8 8 (by decide))⟩
    (clear source.1) (GoHeap.free_apart reply.fresh (front live (Nat.le_add_left 8 48)))
  rw [← ask.link, ← reply.pc] at run
  refine Served.block run fun t got => next t ?_
  have spare := GoHeap.free_spare reply.fresh (Changes.framed got.frame (List.mem_singleton_self _))
  have kept : H.Grown 0 u.mem t.mem := .plain fun x mine => spare x (H.self _ x mine)
  have step2 : StackArea.Step H a (H.charge (24 * n)) s.mem t.mem :=
    ⟨by simpa using step1.grown.trans kept,
      fun x safe off => (spare x safe.live).trans (step1.kept x safe off)⟩
  refine ⟨got.pc, got.stack.trans top.symm, got.thread.trans (reply.thread.trans ask.thread),
    got.slice.2, by rw [got.slice.1]; exact ⟨reply.read, lined⟩, fun i hi used => ?_,
    by rw [got.slice.1]; exact fun i hi => kept.live _ (reply.live i hi),
    by simpa using step0.trans step2, fun j lt x mem => ?_⟩
  · rw [got.slice.1] at used
    exact reply.fresh i hi (step0.grown.live _ used)
  rw [got.slice.1, got.copied j (by omega) lt x mem]
  obtain ⟨fits, -, eq⟩ := small_x mem
  rw [eq, BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact f1.read (source.1.field (24 * j + x.toNat) 8 (by omega))

end BtcLean.Impl.ISA.RV64.SavedStack
