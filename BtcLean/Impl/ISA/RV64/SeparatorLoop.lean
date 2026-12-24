import BtcLean.Impl.ISA.RV64.GoSliceCall
import BtcLean.Impl.ISA.RV64.SeparatorReply

/-!
  # One token of the loop in RV64 removeOpcodeRaw

  Checked claims:
  * A separator is dropped. The first one allocates the buffer and copies
    all bytes before it.
  * Every other token is appended once the buffer exists.
  * In each case the loop head is reached at the next boundary with the
    removal invariant and the caller's bytes intact.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (scriptChunk Stripping)
open BtcLean.Script (Token)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {own keep : Word → Prop} {c : Call}
  {code out rest : List UInt8} {m heap : Memory} {pos next : Nat} {changed : Bool}
  {buf : Word} {s : State} {tok : Token}

/-- The two arms after a complete token, with the record at the next boundary. -/
structure Arm (p : Permissions) (own keep : Word → Prop) (c : Call) (code : List UInt8)
    (m : Memory) (pos next : Nat) (out : List UInt8) (changed : Bool) (buf : Word) (s : State) :
    Prop extends Running p own keep c code m out changed buf s where
  /-- The record stands at the next boundary. -/
  input : Input s.mem (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier code next c.cap
  /-- The saved loop registers. -/
  saved : Locals c.sp buf code.length pos out.length changed s.mem

/-- The loop code at its linked address. -/
theorem Held.main (held : Held c code m) :
    Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m :=
  held.loaded (btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw) (by simp [texts])

/-- It is executable. -/
theorem Frame.text {size : Nat} (frame : Frame p c size) :
    TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size :=
  frame.code (btcdRV64RemoveOpcodeRawBase, btcdRV64RemoveOpcodeRaw) (by simp [texts])

/-- The cursor field of the record. -/
theorem Arm.cursor (arm : Arm p own keep c code m pos next out changed buf s) :
    signed32 (readLE s.mem (c.sp + 116) 4) = (next : Int) := by
  have view := arm.input.view.cursor
  rwa [BitVec.add_assoc] at view

/-- The opcode of the published token selects its arm. -/
theorem Replied.arm (reply : Replied p own keep c code m pos out changed buf 1 s)
    (frame : Frame p c code.length)
    (input : Input s.mem (c.sp + 88) c.src btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier code next c.cap)
    (opcode : readLE s.mem (c.sp + 128) 8 = record btcdRV64OpcodesBase tok.opcode) :
    CheckedArrives p s fun t => Arm p own keep c code m pos next out changed buf t ∧
      t.pc = btcdRV64RemoveOpcodeRawBase + (if tok.opcode = 171 then 196 else 300) := by
  have row := lookup frame.reads tok.opcode
  have first : DataAccess p.readable (record btcdRV64OpcodesBase tok.opcode) 1 := by
    have bound := tok.opcode.toBitVec.isLt
    have index : tok.opcode.toBitVec.zeroExtend 64 =
        BitVec.ofNat 64 tok.opcode.toBitVec.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp
    have at_ : record btcdRV64OpcodesBase tok.opcode =
        btcdRV64OpcodesBase + BitVec.ofNat 64 (tok.opcode.toBitVec.toNat * 32) := by
      rw [record, index, BitVec.ofNat_mul]
      rfl
    rw [at_]
    exact ⟨Nat.mod_one _, frame.reads.records.field _ 1 (by omega)⟩
  have run := tested (r := s.regs) reply.held.main frame.text (Frame.whole frame.read)
    frame.aligned reply.stack reply.result opcode first (reply.held.tables.2 _).1
    reply.held.opSlot
  rw [← reply.pc] at run
  obtain ⟨t, path, pc, sp, g, mem⟩ := run
  exact ⟨t, path, ⟨⟨sp, g.trans reply.thread, by rw [mem]; exact reply.held,
    by rw [mem]; exact reply.kept, by rw [mem]; exact reply.output⟩, by rw [mem]; exact input,
    by rw [mem]; exact reply.saved⟩, pc⟩

/-- The loop head is reached again without a copy. -/
private theorem again (arm : Arm p own keep c code m pos next out changed buf s)
    {capAt lenAt : Word} {after : Bool} {t : State}
    (plan : Stripping code next out after) (same : changed = after)
    (looped : Looped c.sp (s.regs 27) buf capAt lenAt next s.mem t)
    (cap : changed = true → capAt = word code.length)
    (len : changed = true → lenAt = word out.length) :
    Head p own keep c code m next out after buf t := by
  subst same
  have mem := looped.mem
  exact {
    stack := looped.stack
    thread := looped.thread.trans arm.thread
    held := by rw [mem]; exact arm.held
    kept := by rw [mem]; exact arm.kept
    output := by rw [mem]; exact arm.output
    plan := plan
    pc := looped.pc
    input := by rw [mem]; exact arm.input
    tok := looped.tok
    last := looped.last
    bufAt := looped.buf
    capAt := fun yes => looped.cap.trans (cap yes)
    lenAt := fun yes => looped.len.trans (len yes) }

/-- Before the first separator a token leads straight back to the head. -/
theorem Arm.idle (arm : Arm p own keep c code m pos next out false buf s)
    (frame : Frame p c code.length) (pc : s.pc = btcdRV64RemoveOpcodeRawBase + 300)
    (plan : Stripping code next (out ++ scriptChunk code pos next) false) :
    CheckedArrives p s
      (Head p own keep c code m next (out ++ scriptChunk code pos next) false buf) := by
  have nil : buf = 0 := by
    by_contra other
    cases arm.output.mode.mp other
  have small : next < 2 ^ 31 := plan.inside.trans_lt frame.small
  have run := tokenIdle (r := s.regs) arm.held.main frame.text (Frame.whole frame.read)
    frame.aligned arm.stack (arm.saved.buf.trans nil) arm.cursor small
  rw [← pc] at run
  obtain ⟨t, path, capAt, lenAt, looped⟩ := run
  refine ⟨t, path, ?_⟩
  have mem := looped.mem
  exact {
    stack := looped.stack
    thread := looped.thread.trans arm.thread
    held := by rw [mem]; exact arm.held
    kept := by rw [mem]; exact arm.kept
    output := ⟨arm.output.mode, nofun, nofun, nofun, nofun⟩
    plan := plan
    pc := looped.pc
    input := by rw [mem]; exact arm.input
    tok := looped.tok
    last := looped.last
    bufAt := looped.buf.trans nil.symm
    capAt := nofun
    lenAt := nofun }

/-- A later separator leads back to the head with the same buffer. -/
theorem Arm.drop (arm : Arm p own keep c code m pos next out true buf s)
    (frame : Frame p c code.length) (pc : s.pc = btcdRV64RemoveOpcodeRawBase + 196)
    (plan : Stripping code next out true) :
    CheckedArrives p s (Head p own keep c code m next out true buf) := by
  have small : next < 2 ^ 31 := plan.inside.trans_lt frame.small
  have run := separatorAgain (r := s.regs) arm.held.main frame.text (Frame.whole frame.read)
    frame.aligned arm.stack arm.saved.buf (arm.output.mode.mpr rfl) (arm.saved.room rfl)
    (arm.saved.len rfl) arm.cursor small
  rw [← pc] at run
  obtain ⟨t, path, looped⟩ := run
  exact ⟨t, path, again arm plan rfl looped (fun _ => rfl) (fun _ => rfl)⟩

end BtcLean.Impl.ISA.RV64.Separators
