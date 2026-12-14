import BtcLean.Impl.ISA.X86.EvalReaderCall

/-!
  # Returning to the x86-64 interpreter with a one-byte token

  The reader borrows 88 bytes below the link pushed by CALL. Its
  output references point to adjacent fields in the parent frame.

  Checked claims:
  * The saved link and reader frame are disjoint from the parent fields.
  * The linked call advances the cursor and returns the exact opcode,
    leaving the empty data vector and other caller reads intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed read_eight)

set_option maxRecDepth 65536

variable {base sp data fs stop : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {op : UInt8} {tail : List UInt8} {f : Flags}

/-- The reader has two output references within the parent frame. -/
def slots (sp : Word) : Area := ⟨sp - 96, sp + 184#64, sp + 180#64⟩

/-- The reader frame and pushed link lie below the parent and its caller link. -/
theorem belowReader (sp : Word) : DisjointRead (sp - 96) 96 sp 1856 := by
  intro i hi
  rw [BitVec.sub_eq_add_neg sp 96, ← BitVec.sub_sub, BitVec.add_comm sp, BitVec.add_sub_cancel,
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  change 96 ≤ (2 ^ 64 - (2 ^ 64 - 96) + i % 2 ^ 64) % 2 ^ 64
  omega

private theorem short {a : Word} {n : Nat} (h : (slots sp).Clear 96 a n) :
    (slots sp).Clear 88 a n :=
  ⟨fun i hi => le_trans (by decide : 88 ≤ 96) (h.1 i hi), h.2⟩

private theorem linkPosition (sp : Word) : sp - 96 + 88#64 = sp - 8 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

private theorem afterLink {a : Word} {n : Nat} (h : DisjointRead (sp - 96) 96 a n) :
    DisjointRead (sp - 8) 8 a n := by
  rw [← linkPosition]
  exact h.storeField 88 8 (by decide)

private theorem linkClear (sp : Word) : (slots sp).Clear 88 (sp - 8) 8 := by
  have near := afterLink (belowReader sp)
  refine ⟨?_, (near.field 184 8 (by decide)).flip, (near.field 180 4 (by decide)).flip⟩
  change DisjointRead (sp - 96) 88 _ _
  rw [← linkPosition]
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm (sp - 96), BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem readerAccess (read : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable sp 1848) (byte : UserSpan p.readable data 1) :
    GetOp.Access p (slots sp) (sp + 288#64) data := by
  unfold slots
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide),
    Spend.xSlot write (by decide), byte, ?_⟩
  intro _
  refine ⟨Spend.xSlot read (by decide), ?_, DisjointRead.atOffsets sp (by decide),
    DisjointRead.atOffsets sp (by decide)⟩
  exact fun i hi => le_trans (by decide : 88 ≤ 96) ((belowReader sp).field 288 24 (by decide) i hi)

/-- The reader and the resources it uses before pushing the link. -/
structure Reader (p : Permissions) (m : Memory) (base sp fs data : Word) (n : Nat) : Prop where
  /-- The linked reader is present at the same load bias. -/
  code : Mapped (base + 0xd3b0) coreAMD64GetOp m
  /-- The reader is executable. -/
  exec : UserSpan p.executable (base + 0xd3b0) coreAMD64GetOp.size
  /-- The link, reader frame and output stores preserve reader text. -/
  safe : (slots sp).Clear 96 (base + 0xd3b0) coreAMD64GetOp.size
  /-- The reader writes avoid all remaining script bytes. -/
  script : (slots sp).Clear 96 data n
  /-- The first byte is readable. -/
  byte : UserSpan p.readable data 1
  /-- The private frame and the pushed link are readable. -/
  read : UserSpan p.readable (sp - 96) 96
  /-- The prologue and call can write those slots. -/
  write : UserSpan p.writable (sp - 96) 96
  /-- The reader can read the thread canary and cannot overwrite it. -/
  key : UserSpan p.readable (fs + 40) 8 ∧ (slots sp).Clear 96 (fs + 40) 8

/-- The cursor advances one byte and the unallocated data vector stays
empty. Only the two outputs and the child frame including its link can change. -/
def ReadOne (base sp fs script data : Word) (op : UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp script t.regs ∧
  (slots sp).Preserved 96 m t.mem ∧ readLE t.mem (sp + 184#64) 8 = data + 1 ∧
  readLE t.mem (sp + 180#64) 4 = word op.toNat ∧ t.regs 0 = 1 ∧
  Core.Output.Header t.mem (sp + 288#64) 0 0 0

private theorem canonical {a : Word} {n : Nat} {permit : Word → Prop}
    (span : UserSpan permit a n) (pos : 0 < n) : a.toNat < 2 ^ 47 := by
  simpa using (span.2 0 pos).1

/-- Each reader call sets up the represented suffix and the same
three references, preserving the caller's current vector header. -/
theorem Reader.enterWith {buf finish cap : Word} (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (refs : References m sp) (endAt : EndAt m (r 12) stop)
    (size : UserSpan p.readable (r 12 + 28) 4)
    (ptr : UserSpan p.readable (r 12) 8)
    (ex : UserSpan p.executable base body.size)
    (reader : Reader p m base sp fs data (op :: tail).length)
    (view : ScriptRange m data stop (op :: tail)) (cursor : readLE m (sp + 184#64) 8 = data)
    (header : Core.Output.Header m (sp + 288#64) buf finish cap) :
    let pushed := storeLE 8 m (sp - 8) (base + 533)
    (base + 490).toNat < 2 ^ 47 ∧ ∃ rs flags,
      CheckedTrace p ⟨base + 490, r, f, m, fs⟩ ⟨base + 0xd3b0, rs, flags, pushed, fs⟩ ∧
      rs 4 = sp - 8 ∧ rs 6 = stop ∧ rs 7 = sp + 184#64 ∧ rs 2 = sp + 180#64 ∧
      rs 1 = sp + 288#64 ∧
      rs 5 = sp + 1840 ∧ rs 12 = r 12 ∧ GetOp.area rs = slots sp ∧
      (GetOp.area rs).Entry 88 (base + 0xd3b0) coreAMD64GetOp pushed data (rs 6) (op :: tail) ∧
      readLE pushed (rs 4) 8 = base + 533 ∧ (slots sp).Clear 88 (sp - 8) 8 ∧
      Core.Output.Header pushed (rs 1) buf finish cap ∧ Framed m pushed (sp - 8) 8 := by
  have linkWrite : UserSpan p.writable (sp - 8) 8 := by
    rw [← linkPosition]
    exact reader.write.field 88 8 (by decide)
  obtain ⟨canonicalPC, ⟨pc, rs, flags, heap, seg⟩, path, dest, child, it, last, dst, vec, same,
      tls, saved, obj⟩ :=
    callReader (f := f) (fs := fs) mapped access linkWrite top bp refs endAt size ptr
      (canonical reader.exec (by decide +kernel)) ex
  dsimp only at dest child it last dst vec same tls saved obj
  subst pc heap seg
  let pushed := storeLE 8 m (sp - 8) (base + 533)
  have frame : Framed m pushed (sp - 8) 8 := fun _ _ gap => gap.read_store _ _
  have area : GetOp.area rs = slots sp := by
    rw [GetOp.area, child, it, dst, slots, BitVec.sub_sub]
    rfl
  have entry : (GetOp.area rs).Entry 88 (base + 0xd3b0) coreAMD64GetOp pushed data (rs 6)
      (op :: tail) := by
    rw [area, last]
    have gap := belowReader sp
    refine ⟨?_, ?_, DisjointRead.atOffsets sp (by decide), short reader.safe,
      frame.mapped (afterLink reader.safe.1) reader.code, short reader.script,
      view.after (fun _ => frame.byte (afterLink reader.script.1)), ?_⟩
    · exact fun i hi => le_trans (by decide : 88 ≤ 96) (gap.field 184 8 (by decide) i hi)
    · exact fun i hi => le_trans (by decide : 88 ≤ 96) (gap.field 180 4 (by decide) i hi)
    · exact (frame _ _ ((afterLink gap).field 184 8 (by decide))).trans cursor
  have link : readLE pushed (rs 4) 8 = base + 533 := by
    rw [child]
    exact read_eight ..
  refine ⟨canonicalPC, rs, flags, path, child, last, it, dst, vec, saved.trans bp, obj,
    area, entry, link, linkClear sp, ?_, frame⟩
  rw [vec]
  exact VectorFrame.header frame ((afterLink (belowReader sp)).field 288 24 (by decide)) header

/-- From the first length load, the linked CALL sets up all three
output fields, the represented script range, the saved return word
and the two frame registers used after the reader returns. -/
theorem Reader.enter (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (refs : References m sp) (endAt : EndAt m (r 12) stop)
    (size : UserSpan p.readable (r 12 + 28) 4)
    (ptr : UserSpan p.readable (r 12) 8)
    (ex : UserSpan p.executable base body.size)
    (reader : Reader p m base sp fs data (op :: tail).length)
    (view : ScriptRange m data stop (op :: tail)) (cursor : readLE m (sp + 184#64) 8 = data)
    (empty : Core.Output.Header m (sp + 288#64) 0 0 0) :
    let pushed := storeLE 8 m (sp - 8) (base + 533)
    (base + 490).toNat < 2 ^ 47 ∧ ∃ rs flags,
      CheckedTrace p ⟨base + 490, r, f, m, fs⟩ ⟨base + 0xd3b0, rs, flags, pushed, fs⟩ ∧
      rs 4 = sp - 8 ∧ rs 7 = sp + 184#64 ∧ rs 2 = sp + 180#64 ∧ rs 1 = sp + 288#64 ∧
      rs 5 = sp + 1840 ∧ rs 12 = r 12 ∧ GetOp.area rs = slots sp ∧
      (GetOp.area rs).Entry 88 (base + 0xd3b0) coreAMD64GetOp pushed data (rs 6) (op :: tail) ∧
      readLE pushed (rs 4) 8 = base + 533 ∧ (slots sp).Clear 88 (sp - 8) 8 ∧
      Core.Output.Header pushed (rs 1) 0 0 0 ∧ Framed m pushed (sp - 8) 8 := by
  obtain ⟨valid, rs, fl, path, child, _, it, dst, vec, bp, obj, area, entry, link,
      clear, hdr, frame⟩ :=
    reader.enterWith (f := f) mapped access top bp refs endAt size ptr ex view cursor empty
  exact ⟨valid, rs, fl, path, child, it, dst, vec, bp, obj, area, entry, link, clear, hdr, frame⟩

/-- From the first length load through the linked return, the interpreter
reads OP_0 or any opcode above OP_PUSHDATA4, preserving the data vector
and the rest of its frame outside the two output references. -/
theorem readOne (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (refs : References m sp) (endAt : EndAt m (r 12) stop)
    (size : UserSpan p.readable (r 12 + 28) 4)
    (ptr : UserSpan p.readable (r 12) 8)
    (ex : UserSpan p.executable base body.size)
    (reader : Reader p m base sp fs data (op :: tail).length)
    (view : ScriptRange m data stop (op :: tail)) (cursor : readLE m (sp + 184#64) 8 = data)
    (kind : op = 0 ∨ 78 < op.toNat) (empty : Core.Output.Header m (sp + 288#64) 0 0 0) :
    CheckedArrives p ⟨base + 490, r, f, m, fs⟩ (ReadOne base sp fs (r 12) data op m) := by
  obtain ⟨canonicalPC, rs, flags, path, child, it, dst, vec, saved, obj, area, entry,
    link, clear, hdr, frame⟩ :=
    Reader.enter (f := f) mapped access top bp refs endAt size ptr ex reader view cursor empty
  have run := GetOp.returns_one (f := flags) entry kind
    (by rw [area, vec]; exact readerAccess access write reader.byte)
    (fun _ => hdr)
    (by rw [area]; exact short reader.key.2)
    (by rw [area, child]; exact clear) reader.key.1
    (by rw [area]; exact reader.read)
    (by rw [area]; simpa [slots] using reader.write.field 0 88 (by decide))
    (by rw [link]; exact (ex.2 533 (by decide +kernel)).1) reader.exec
  obtain ⟨before, t, steps, _, step, ⟨ret, thread, restored, keep, _⟩, next, code, ok, header⟩ :=
    run
  rw [area] at keep
  rw [it] at next
  rw [dst] at code
  rw [vec] at header
  obtain ⟨rsp, _, rbp, script, _⟩ := restored
  refine ⟨canonicalPC, t, path.trans (steps.tail step), ret.trans link, thread,
    ⟨?_, rbp.trans saved, script.trans obj⟩, ?_, next, code, ok, header ?_⟩
  · rw [rsp, child, BitVec.sub_add_cancel]
  · intro a n gap
    exact (keep _ _ (short gap)).trans (frame _ _ (afterLink gap.1))
  · intro zero
    have h := congrArg BitVec.toNat zero
    have bound := access.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    change (sp.toNat + 288) % 2 ^ 64 = 0 at h
    omega

end BtcLean.Impl.ISA.X86.Eval
