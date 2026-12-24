import BtcLean.Impl.ISA.RV64.SeparatorLoop

/-!
  # The copying steps of RV64 removeOpcodeRaw

  Checked claims:
  * The first separator leads to the loop head with a fresh buffer that
    holds all bytes before it.
  * A later token leads to the loop head with its bytes appended.
  * The move and the allocation spare every protected byte.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (scriptChunk scriptChunk_length scriptChunk_get Stripping)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {K : Word → Prop} {c : Call}
  {code out chunk : List UInt8} {m heap : Memory} {pos next : Nat} {changed first : Bool}
  {buf src : Word} {s : State}

/-- The record at a cursor depends only on its own bytes and the memory facts. -/
theorem input_kept (input : Input m (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier code pos c.cap) (held : Held c code heap)
    (same : ∀ x, K x → heap x = m x) (span : Span K (c.sp + 88) 88) :
    Input heap (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier code pos c.cap := by
  have slot (off n : Nat) (fits : off + n ≤ 88) := read_kept same (span.field off n fits)
  refine ⟨⟨?_, (slot 8 8 (by decide)).trans input.view.size, ?_, held.script⟩, held.tables,
    (slot 16 8 (by decide)).trans input.capacity, (slot 72 8 (by decide)).trans input.clear,
    held.barrier⟩
  · have base := slot 0 8 (by decide)
    rw [show c.sp + 88 + BitVec.ofNat 64 0 = c.sp + 88 from BitVec.add_zero _] at base
    exact base.trans input.view.basePtr
  have cursor := slot 28 4 (by decide)
  rw [show (28 : Word) = BitVec.ofNat 64 28 from rfl, cursor]
  exact input.view.cursor

/-- The three header words in the saved registers of a copy. -/
structure Headed (sp buf : Word) (size len : Nat) (m : Memory) : Prop where
  /-- The output pointer. -/
  buf : readLE m (sp + 176) 8 = buf
  /-- The output length after the copy. -/
  len : readLE m (sp + 56) 8 = word len
  /-- The output capacity. -/
  room : readLE m (sp + 64) 8 = word size

/-- From the call of the move, the bytes are appended and the loop head is
reached. -/
private theorem copied (moves : Moves p lib) (frame : Frame p c code.length)
    (owned : Owned H m c code.length)
    (run : Running p H c code m out true buf s)
    (input : Input s.mem (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier code next c.cap)
    (header : Headed c.sp buf code.length (out.length + chunk.length) s.mem)
    (pc : s.pc = btcdRV64MemmoveTrampolineBase)
    (link : s.regs 1 = btcdRV64RemoveOpcodeRawBase + (if first then 286 else 412))
    (dstAt : s.regs 10 = buf + word out.length) (srcAt : s.regs 11 = src)
    (sizeAt : s.regs 12 = word chunk.length) (read : Span p.readable src chunk.length)
    (bytes : ∀ i (hi : i < chunk.length), s.mem (src + word i) = chunk[i].toBitVec)
    (plan : Stripping code next (out ++ chunk) true) :
    Served p lib (Head p H c code m next (out ++ chunk) true buf) s := by
  have room := plan.room.trans plan.inside
  have small := frame.small
  rw [List.length_append] at room
  refine moves.append (size := code.length)
    (run.held.loaded (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline) (by simp [texts]))
    (frame.code (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline) (by simp [texts]))
    (run.held.loaded (btcdRV64MemmoveBase, btcdRV64Memmove) (by simp [texts])) pc link
    (by cases first <;> decide) dstAt srcAt sizeAt room (by omega) read (run.output.write rfl)
    bytes (run.output.stored rfl) fun t at_ sp g writes stored => ?_
  have calm := GoHeap.free_spare (run.output.fresh rfl) writes
  have spared : ∀ x, H.Safe c.sp m x → t.mem x = s.mem x := fun x safe => calm x safe.live
  have quiet : H.Grown 0 s.mem t.mem := .plain fun x mine => calm x (H.self m x mine)
  have held := run.held.spared owned spared
  have slot (off n : Nat) (fits : off + n ≤ 225) :=
    read_kept spared (owned.frame.field off n fits)
  have input' := input_kept input held spared (owned.frame.field 88 88 (by decide))
  have cursor := input'.view.cursor
  rw [BitVec.add_assoc] at cursor
  have back := copyReturn (r := t.regs) (first := first) held.main frame.text
    (Frame.whole frame.read) frame.aligned (sp.trans run.stack)
    ((slot 176 8 (by decide)).trans header.buf) ((slot 56 8 (by decide)).trans header.len)
    ((slot 64 8 (by decide)).trans header.room) cursor (plan.inside.trans_lt small)
  rw [← at_] at back
  refine Served.block back fun u looped => .done ?_
  have mem := looped.mem
  exact {
    stack := looped.stack
    thread := looped.thread.trans (g.trans run.thread)
    held := by rw [mem]; exact held
    kept := fun x k off => by rw [mem, spared x k]; exact run.kept x k off
    output := ⟨run.output.mode, run.output.read, run.output.write, run.output.fresh,
      fun yes i hi => by rw [mem]; exact quiet.live _ (run.output.live yes i hi),
      by rw [mem]; simpa using run.output.grown.trans quiet, fun _ => by rw [mem]; exact stored⟩
    plan := plan
    pc := looped.pc
    input := by rw [mem]; exact input'
    tok := looped.tok
    last := looped.last
    bufAt := looped.buf
    capAt := fun _ => looped.cap
    lenAt := fun _ => by rw [looped.len, List.length_append] }

/-- The words that a copy saves avoid the record and stay in the locals. -/
private def spots (sp : Word) : List (Word × Nat) := [(sp + 56, 16), (sp + 176, 8)]

private theorem spots_in (sp : Word) (m : Memory) (v : Word) :
    Changes (spots sp) m (storeLE 8 m (sp + 56) v) ∧
    Changes (spots sp) m (storeLE 8 m (sp + 64) v) ∧
    Changes (spots sp) m (storeLE 8 m (sp + 176) v) :=
  ⟨Changes.store (base := sp + 56) (size := 16) (off := 0) (by simp [spots]) (by decide)
      (BitVec.add_zero _).symm _ _,
    Changes.store (base := sp + 56) (size := 16) (off := 8) (by simp [spots]) (by decide)
      (by rw [BitVec.add_assoc]; rfl) _ _,
    Changes.store (base := sp + 176) (size := 8) (off := 0) (by simp [spots]) (by decide)
      (BitVec.add_zero _).symm _ _⟩

private theorem spots_locals (writes : Changes (spots c.sp) m heap) : Changes c.writes m heap := by
  intro x off
  refine writes x fun r mem => ?_
  have high := off (c.sp + 8, 184) (by simp [Call.writes])
  have bound := c.sp.isLt
  have place := x.isLt
  simp only [spots, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at high ⊢ <;> omega

private theorem spots_record (frame : Frame p c code.length) :
    Span (Outside (spots c.sp)) (c.sp + 88) 88 := by
  refine ⟨(Frame.stack frame.write 88 88 (by decide)).1, fun i hi r mem => ?_⟩
  have bound := c.sp.isLt
  simp only [spots, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;>
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat] <;> omega

/-- A later token is appended. -/
theorem Arm.append (arm : Arm p H c code m pos next out true buf s) (moves : Moves p lib)
    (frame : Frame p c code.length) (owned : Owned H m c code.length)
    (pc : s.pc = btcdRV64RemoveOpcodeRawBase + 300) (order : pos < next) (room : out.length ≤ pos)
    (plan : Stripping code next (out ++ scriptChunk code pos next) true) :
    Served p lib (Head p H c code m next (out ++ scriptChunk code pos next) true buf)
      s := by
  have small := frame.small
  have inside := plan.inside
  have fits := frame.room
  have width := scriptChunk_length (cut := pos) inside
  have run := appendCall (r := s.regs) arm.held.main frame.text frame.main
    (Frame.whole frame.write) (Frame.whole frame.read) frame.aligned arm.stack arm.saved.buf
    (arm.output.mode.mpr rfl) arm.saved.last arm.cursor arm.held.srcSlot arm.held.capSlot
    (arm.saved.len rfl) (arm.saved.room rfl) order.le inside room fits.1 fits.2 small
  rw [← pc] at run
  refine Served.block run fun w ⟨at_, link, sp, g, dst, src, size, mem⟩ => ?_
  have writes : Changes (spots c.sp) s.mem w.mem := by
    rw [mem, appendSaved]
    exact ((spots_in _ _ _).1.trans (spots_in _ _ _).2.2).trans (spots_in _ _ _).2.1
  have held := arm.held.after frame (spots_locals writes)
  rw [ite_eq_left (by omega : pos < c.cap)] at src
  refine copied (first := false) moves frame owned ⟨sp, g.trans arm.thread, held,
    fun x k off => (spots_locals writes x (Call.spared_outside off)).trans (arm.kept x k off),
    arm.output.after owned (by omega) (spots_locals writes)⟩
    (input_kept arm.input held writes (spots_record frame)) ?_ at_ link dst src
    (by rw [width]; exact size) (by rw [width]; exact frame.reads.script.field _ _ (by omega))
    (fun i hi => ?_) plan
  · rw [mem, width]
    unfold appendSaved
    refine ⟨?_, ?_, Scan.read_eight _ _ _⟩
    all_goals
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _
  rw [scriptChunk_get hi (by omega), BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact held.script _ _

/-- The first separator allocates the buffer and copies the bytes before it. -/
theorem Arm.reserve (arm : Arm p H c code m pos next out false buf s) (moves : Moves p lib)
    (alloc : Allocates p lib H)
    (frame : Frame p c code.length) (owned : Owned H m c code.length)
    (pc : s.pc = btcdRV64RemoveOpcodeRawBase + 196) (order : pos < next)
    (same : out = code.take pos) (plan : Stripping code next out true) :
    Served p lib (fun t => ∃ buf, Head p H c code m next out true buf t) s := by
  have small := frame.small
  have inside := plan.inside
  have nil : buf = 0 := by
    by_contra other
    cases arm.output.mode.mp other
  have run := reserveCall (r := s.regs) arm.held.main frame.text (Frame.whole frame.read)
    frame.aligned arm.stack (arm.saved.buf.trans nil) arm.held.sizeSlot
  rw [← pc] at run
  refine Served.block run fun u ⟨at_, link, sp, g, type, empty, size, mem⟩ => ?_
  have held : Held c code u.mem := by rw [mem]; exact arm.held
  refine alloc.enter
    (held.loaded (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline) (by simp [texts]))
    (frame.code (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline) (by simp [texts]))
    (held.loaded (btcdRV64MakeSliceBase, btcdRV64MakeSlice) (by simp [texts])) held.type
    frame.reads.type at_ link (by decide) type empty size (by omega)
    (by
      have start := arm.output.grown.room
      have enough := owned.room
      rw [mem]
      simp only [Bool.false_eq_true, ↓reduceIte] at start
      omega) fun v reply => ?_
  have before : H.Grown 0 m u.mem := by rw [mem]; exact arm.output.grown
  have spared : ∀ x, H.Safe c.sp m x → v.mem x = s.mem x := by
    intro x safe
    rw [← mem]
    refine reply.kept x ?_
    rw [sp]
    exact safe.grown before
  have later := arm.held.spared owned spared
  have some : v.regs 10 ≠ 0 := by
    intro zero
    have free := reply.fresh 0 (by omega)
    rw [zero] at free
    exact free (H.nil _)
  have last : signed32 (readLE v.mem (c.sp + 52) 4) = (pos : Int) := by
    rw [show (52 : Word) = BitVec.ofNat 64 52 from rfl,
      read_kept spared (owned.frame.field 52 4 (by decide))]
    exact arm.saved.last
  have call := firstCall (r := v.regs) later.main frame.text frame.main
    (Frame.whole frame.write) (Frame.whole frame.read) frame.aligned (reply.stack.trans sp) rfl last
    later.srcSlot later.sizeSlot later.capSlot (by omega : pos ≤ code.length) frame.room.1
    frame.room.2 small
  rw [← reply.pc.trans link] at call
  refine Served.block call fun w ⟨start, back, sp', g', dst, src, count, mem'⟩ => ?_
  have writes : Changes (spots c.sp) v.mem w.mem := by
    rw [mem', headerSaved]
    exact ((spots_in _ _ _).2.1.trans (spots_in _ _ _).1).trans (spots_in _ _ _).2.2
  have final := later.after frame (spots_locals writes)
  have quiet := owned.quiet (spots_locals writes)
  have length : out.length = pos := by rw [same, List.length_take, min_eq_left (by omega)]
  have input := input_kept (input_kept arm.input later spared (owned.frame.field 88 88 (by decide)))
    final writes (spots_record frame)
  refine Served.mono (copied (first := true) (out := []) (chunk := out) (buf := v.regs 10)
    (m := m) moves frame owned ⟨sp', g'.trans (reply.thread.trans (g.trans arm.thread)), final,
      fun x k off => (spots_locals writes x (Call.spared_outside off)).trans
        ((spared x k).trans (arm.kept x k off)),
      ⟨⟨fun _ => rfl, fun _ => some⟩, fun _ => reply.read, fun _ => reply.write,
        fun _ i hi old => reply.fresh i hi (before.live _ old),
        fun _ i hi => quiet.live _ (reply.live i hi),
        by simpa using (before.trans reply.grown).trans quiet,
        fun _ i hi => absurd hi (Nat.not_lt_zero i)⟩⟩ input ?_ start back
    (by rw [dst]; exact (BitVec.add_zero _).symm) src (by rw [length]; exact count)
    (by rw [length]; simpa using frame.reads.script.field 0 pos (by omega)) (fun i hi => ?_) plan)
    fun t head => ⟨_, head⟩
  · rw [mem', List.length_nil, Nat.zero_add, length]
    unfold headerSaved
    refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩
    all_goals
      repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _
  subst same
  rw [List.getElem_take]
  exact final.script i _

end BtcLean.Impl.ISA.RV64.Separators
