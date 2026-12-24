import BtcLean.Impl.ISA.RV64.SeparatorRead

/-!
  # Both tokenizer returns in RV64 removeOpcodeRaw

  Checked claims:
  * The call meets all access conditions of the tokenizer at any address.
  * After a complete token the record stands at the next boundary and holds
    the opcode of that token.
  * At the end of the script the call returns zero.
  * Both returns keep the saved words, the output and the caller's bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script (Token)

set_option maxRecDepth 32768

variable {p : Permissions} {own keep : Word → Prop} {c : Call} {code out rest : List UInt8}
  {m heap : Memory} {pos size : Nat} {changed : Bool} {buf bit : Word} {s t : State} {tok : Token}

/-- The tokenizer's link slot lies 104 bytes below the frame base. -/
theorem link_slot (sp : Word) : Next.frame sp = sp - 104 := (BitVec.sub_eq_add_neg _ _).symm

/-- Its second spill lies in the locals of the caller. -/
theorem spill_slot (sp : Word) : Next.frame sp + 112 = sp + 8 := by
  rw [Next.frame, BitVec.add_assoc]
  rfl

private theorem aligned_at {off : Nat} (frame : Frame p c size) (slot : off % 8 = 0) :
    (c.sp + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have even := frame.aligned
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem link_access {P : Word → Prop} (frame : Frame p c size)
    (area : Span P (c.sp - 104) 329) : DataAccess P (Next.frame c.sp) 8 := by
  rw [link_slot]
  refine ⟨?_, by simpa using area.field 0 8 (by decide)⟩
  have even := frame.aligned
  have bound := c.sp.isLt
  simp only [BitVec.toNat_sub, BitVec.reduceToNat]
  omega

/-- The stack area misses the script, the tables and the barrier flag. -/
theorem Frame.tables (frame : Frame p c size) : OutsideTables (c.sp - 104) 329 c.src size
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
  ⟨frame.away.script.2, frame.away.slot.2, frame.away.records.2, frame.away.hits.2⟩

private theorem place (sp : Word) (off : Nat) :
    sp - 104 + BitVec.ofNat 64 (104 + off) = sp + BitVec.ofNat 64 off := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc,
    show sp - 104 + BitVec.ofNat 64 104 = sp from BitVec.sub_add_cancel _ 104]

/-- The call may enter the tokenizer. -/
theorem Called.entry (call : Called p own keep c code m pos out changed buf s)
    (frame : Frame p c code.length) : Next.EntryAccess p s.regs := by
  constructor
  · exact frame.code (btcdRV64NextBase, btcdRV64Next) (by simp [texts])
  · rw [call.thread]
    exact ⟨frame.guardAligned, frame.reads.guard⟩
  · rw [call.stack]
    exact link_access frame frame.write
  · rw [call.stack]
    exact link_access frame frame.read
  · rw [call.receiver]
    exact Frame.stack frame.read 88 88 (by decide)
  rw [call.receiver]
  exact aligned_at (off := 88) frame (by decide)

/-- The records of the opcode table are aligned and readable. -/
theorem lookup (reads : Reads p.readable c size) (op : UInt8) :
    Next.LookupAccess p c.src size op := by
  have bound := op.toBitVec.isLt
  refine ⟨⟨by decide, reads.slot⟩, ⟨by decide, by simpa using reads.records.field 0 1 (by decide)⟩,
    reads.script, ?_⟩
  have index : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have at_ : record btcdRV64OpcodesBase op + 24 =
      btcdRV64OpcodesBase + BitVec.ofNat 64 (op.toBitVec.toNat * 32 + 24) := by
    rw [record, index, BitVec.ofNat_add, BitVec.ofNat_mul, ← BitVec.add_assoc]
    rfl
  rw [at_]
  refine ⟨?_, reads.records.field _ 8 (by omega)⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show btcdRV64OpcodesBase.toNat = 0xa74aa0 from rfl]
  omega

/-- The call meets the conditions of a token read. -/
theorem Called.access (call : Called p own keep c code m pos out changed buf s)
    (frame : Frame p c code.length) (lt : pos < code.length) :
    Next.PushAccess p s.regs s.mem c.src code pos c.cap lt := by
  have clear := frame.tables
  have text := frame.codeAway (t := (btcdRV64NextBase, btcdRV64Next)) (by simp [texts])
  have barrier : DisjointRead (c.sp - 104) 329 btcdRV64Barrier 4 := frame.away.barrier.2
  refine ⟨frame.small, frame.room.1, frame.room.2, call.entry frame, lookup frame.reads _, ?_, ?_,
    ⟨by decide, frame.reads.barrier⟩, call.held.loaded (btcdRV64NextBase, btcdRV64Next)
      (by simp [texts]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [call.receiver]
    exact Frame.stack frame.write 88 88 (by decide)
  · rw [call.stack, spill_slot]
    exact ⟨aligned_at (off := 8) frame (by decide),
      Frame.stack frame.write 8 8 (by decide)⟩
  · rw [call.thread, call.stack]
    exact call.held.guard
  · rw [call.link]
    decide
  · rw [call.receiver]
    exact call.input
  · rw [call.stack, call.receiver, Next.frame]
    refine ⟨DisjointRead.atOffsets _ (by decide), ?_, ?_⟩
    all_goals rw [← Next.frame, link_slot]
    · simpa using clear.field 0 8 (by decide)
    simpa using barrier.storeField 0 8 (by decide)
  · rw [call.stack, call.receiver, spill_slot]
    refine ⟨DisjointRead.atOffsets _ (by decide), ?_, ?_⟩
    · have part := clear.field (104 + 8) 8 (by decide)
      rwa [place] at part
    have part := barrier.storeField (104 + 8) 8 (by decide)
    rwa [place] at part
  · rw [call.receiver]
    have part := clear.field (104 + 88) 88 (by decide)
    rwa [place] at part
  · rw [call.receiver]
    have part := barrier.storeField (104 + 88) 88 (by decide)
    rwa [place] at part
  · rw [call.stack, link_slot]
    simpa using text.storeField 0 8 (by decide)
  rw [call.receiver]
  have part := text.storeField (104 + 88) 88 (by decide)
  rwa [place] at part

private theorem kept_changes (receiver : s.regs 10 = c.sp + 88) (stack : s.regs 2 = c.sp)
    (kept : Next.Preserves s.regs s.mem heap) : Changes c.writes s.mem heap := by
  intro x off
  have low := off (c.sp - 104, 8) (by simp [Call.writes])
  have high := off (c.sp + 8, 184) (by simp [Call.writes])
  dsimp only at low high
  have one {b : Word} {k : Nat} (gap : k ≤ (x - b).toNat) : DisjointRead b k x 1 := by
    intro i lt
    obtain rfl : i = 0 := by omega
    simpa using gap
  have inner (k n : Nat) (fits : 8 ≤ k ∧ k + n ≤ 192) :
      n ≤ (x - (c.sp + BitVec.ofNat 64 k)).toNat := by
    have bound := c.sp.isLt
    have place := x.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat] at high ⊢
    omega
  have same := kept x 1 (by rw [receiver]; exact one (inner 88 88 (by decide)))
    (by rw [stack, link_slot]; exact one low)
    (by rw [stack, spill_slot]; exact one (inner 8 8 (by decide)))
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

private theorem reply (call : Called p own keep c code m pos out changed buf s)
    (frame : Frame p c code.length) (owned : Owned own keep c code.length)
    (room : out.length ≤ code.length) (pc : t.pc = s.regs 1) (sp : t.regs 2 = s.regs 2)
    (g : t.regs 27 = s.regs 27) (result : t.regs 10 = bit)
    (kept : Next.Preserves s.regs s.mem t.mem) :
    Replied p own keep c code m pos out changed buf bit t := by
  have writes := kept_changes call.receiver call.stack kept
  have read (off : Word) (n : Nat) (a : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 88).toNat)
      (b : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - (-104)).toNat)
      (d : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 8).toNat) :
      readLE t.mem (c.sp + off) n = readLE s.mem (c.sp + off) n := by
    apply kept
    · rw [call.receiver]
      exact DisjointRead.atOffsets _ a
    · rw [call.stack]
      exact DisjointRead.atOffsets _ b
    rw [call.stack, spill_slot]
    exact DisjointRead.atOffsets _ d
  have saved := call.saved
  exact {
    stack := sp.trans call.stack
    thread := g.trans call.thread
    held := call.held.after frame writes
    kept := fun x k off => (writes x (Call.off_outside off)).trans (call.kept x k off)
    output := call.output.after owned room writes
    pc := pc.trans call.link
    result := result
    saved := {
      buf := (read 176 8 (by decide) (by decide) (by decide)).trans saved.buf
      last := by rw [read 52 4 (by decide) (by decide) (by decide)]; exact saved.last
      len := fun yes => (read 56 8 (by decide) (by decide) (by decide)).trans (saved.len yes)
      room := fun yes => (read 64 8 (by decide) (by decide) (by decide)).trans (saved.room yes) } }

/-- Before the end, the call publishes the next token. -/
theorem Called.read (call : Called p own keep c code m pos out changed buf s)
    (frame : Frame p c code.length) (owned : Owned own keep c code.length)
    (room : out.length ≤ code.length) (lt : pos < code.length)
    (parsed : Token.read code[pos] (code.drop (pos + 1)) = some (tok, rest)) :
    CheckedArrives p s fun t => Replied p own keep c code m pos out changed buf 1 t ∧
      Input t.mem (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier code (pos + tok.byteSize) c.cap ∧
      readLE t.mem (c.sp + 128) 8 = record btcdRV64OpcodesBase tok.opcode := by
  obtain ⟨last, t, path, _, step, pc, _, sp, g, result, kept, _, published, _⟩ :=
    Next.checked_readSlice (call.access frame lt) parsed
  rw [← call.pc] at path
  rw [call.receiver] at published
  refine ⟨t, path.tail step, reply call frame owned room pc sp g result kept, ?_, ?_⟩
  · have input := published.2.2.1
    rwa [(Spend.tokenCursor lt parsed).1] at input
  have slot := published.2.2.2.2.1
  rwa [BitVec.add_assoc] at slot

/-- At the end, the call returns zero. -/
theorem Called.stop (call : Called p own keep c code m code.length out changed buf s)
    (frame : Frame p c code.length) (owned : Owned own keep c code.length)
    (room : out.length ≤ code.length) :
    CheckedArrives p s (Replied p own keep c code m code.length out changed buf 0) := by
  have text := frame.codeAway (t := (btcdRV64NextBase, btcdRV64Next)) (by simp [texts])
  obtain ⟨last, t, path, _, step, pc, _, sp, g, result, mem⟩ :=
    Next.checked_stopped s.regs s.mem (call.entry frame)
      (call.held.loaded (btcdRV64NextBase, btcdRV64Next) (by simp [texts]))
      (by rw [call.thread, call.stack]; exact call.held.guard)
      (by rw [call.stack, link_slot]; simpa using text.storeField 0 8 (by decide))
      (by rw [call.stack, call.receiver]; exact DisjointRead.atOffsets _ (by decide))
      (by rw [call.link]; decide)
      (by rw [call.receiver]; exact stopped_at_end call.input.view frame.small le_rfl)
  rw [← call.pc] at path
  refine ⟨t, path.tail step, reply call frame owned room pc sp g result ?_⟩
  intro a n _ gap _
  rw [mem]
  exact gap.read_store _ _

end BtcLean.Impl.ISA.RV64.Separators
