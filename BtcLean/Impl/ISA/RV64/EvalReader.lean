import BtcLean.Impl.ISA.RV64.EvalReaderCall
import BtcLean.Impl.ISA.RV64.GetOpChecked

/-!
  # The first RV64 token through the linked reader call

  The loop passes three references into its own frame. GetScriptOp
  uses the 112 bytes immediately below that frame. Only the cursor
  and opcode slots can change inside the interpreter.

  Checked claims:
  * All three references are aligned and distinct from the reader frame.
  * Both storage modes reach the linked reader and return to the loop
    with a successful one-byte token and an empty data vector.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data guard : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {op : UInt8} {tail : List UInt8}

/-- The linked reader borrows two output fields in the interpreter frame. -/
def slots (sp : Word) : Area := ⟨sp + -112, sp + 208, sp + 204⟩

/-- The reader frame ends exactly where the interpreter frame starts. -/
theorem belowReader (sp : Word) : DisjointRead (sp + -112) 112 sp 1744 := by
  intro i hi
  rw [← BitVec.sub_sub, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  change 112 ≤ (2^64 - (2^64 - 112) + i % 2^64) % 2^64
  omega

private theorem readerAccess (read : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (byte : DataAccess p.readable data 1) :
    GetOp.Access p (slots sp) (sp + 312) data := by
  unfold slots
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot write aligned (by decide) (by decide) (by decide),
    Spend.rvSlot write aligned (by decide) (by decide) (by decide), byte, ?_⟩
  intro _
  have atVec : DataAccess p.readable (sp + 312) 8 :=
    Spend.rvSlot read aligned (by decide) (by decide) (by decide)
  exact ⟨read.field 312 24 (by decide), atVec.1, (belowReader sp).field 312 24 (by decide),
    DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp (by decide)⟩

/-- A loaded reader and the permissions and separation needed by its
private stack, the guard and the unread suffix. -/
structure Reader (p : Permissions) (m : Memory) (base sp guard data : Word) (n : Nat) : Prop where
  /-- The called function is present at the interpreter's load bias. -/
  code : Text.Mapped (base + 0xa50a) coreRV64GetOp m
  /-- All instructions in the reader are executable. -/
  exec : TextAccess p (base + 0xa50a) coreRV64GetOp.size
  /-- All writes avoid the reader text. -/
  safe : (slots sp).Clear 112 (base + 0xa50a) coreRV64GetOp.size
  /-- The script suffix is separate from the reader writes. -/
  script : (slots sp).Clear 112 data n
  /-- The opcode byte is readable. -/
  byte : DataAccess p.readable data 1
  /-- The child can reload its saved registers. -/
  read : Span p.readable (sp + -112) 112
  /-- The child can spill to its private frame. -/
  write : Span p.writable (sp + -112) 112
  /-- The guard indirection remains readable after saving the link. -/
  cell : DataAccess p.readable (base + 0x6bba48#64) 8 ∧
    readLE m (base + 0x6bba48#64) 8 = guard ∧ DisjointRead (sp + -112) 112 (base + 0x6bba48#64) 8
  /-- All reader writes preserve the readable guard. -/
  key : DataAccess p.readable guard 8 ∧ (slots sp).Clear 112 guard 8

/-- The interpreter recovers the advanced cursor, opcode and all its
saved registers. The reader leaves the supplied data vector empty. -/
def ReadOne (base data : Word) (op : UInt8) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 400 ∧ GetOp.Restored (put r 1 (base + 400)) t.regs ∧
  (slots (r 2)).Preserved 112 m t.mem ∧ readLE t.mem (r 2 + 208) 8 = data + 1 ∧
  readLE t.mem (r 2 + 204) 4 = word op.toNat ∧ t.regs 10 = 1 ∧
  Core.Output.Header t.mem (r 2 + 312) 0 0 0

/-- From the start of an iteration the linked reader returns to the
interpreter with OP_0 or any opcode above OP_PUSHDATA4, consuming
one byte and preserving all reads outside its frame and two outputs. -/
theorem readOne (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (refs : References m (r 2)) (endAt : EndAt m (r 18) (r 27))
    (size : DataAccess p.readable (r 18 + 28) 4)
    (ptr : DataAccess p.readable (r 18) 8)
    (ex : TextAccess p base body.size)
    (reader : Reader p m base (r 2) guard data (op :: tail).length)
    (view : ScriptRange m data (r 27) (op :: tail))
    (cursor : readLE m (r 2 + 208) 8 = data)
    (kind : op = 0 ∨ 78 < op.toNat) (empty : Core.Output.Header m (r 2 + 312) 0 0 0) :
    CheckedArrives p ⟨base + 372, r, m⟩ (ReadOne base data op r m) := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, link, it, stop, dst, vec, same, kept⟩ :=
    callReader mapped access aligned refs endAt size ptr ex
  dsimp only at dest link it stop dst vec same kept
  subst pc heap
  have area : GetOp.area rs = slots (r 2) := by
    simp only [GetOp.area, slots, it, dst, kept 2 (by decide) (by decide)]
  have enter : (GetOp.area rs).Entry 112 (base + 0xa50a) coreRV64GetOp m data (rs 11)
      (op :: tail) := by
    rw [area, stop]
    exact ⟨(belowReader _).field 208 8 (by decide), (belowReader _).field 204 4 (by decide),
      DisjointRead.atOffsets _ (by decide), reader.safe, reader.code, reader.script,
      view, cursor⟩
  have cell : GetOp.guardAddress (base + 0xa50a) m = guard := by
    rw [GetOp.guardAddress, BitVec.add_assoc]
    exact reader.cell.2.1
  have align : (GetOp.area rs).sp.toNat % 8 = 0 := by
    rw [area]
    change (r 2 + -112).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change ((r 2).toNat + 18446744073709551504) % 2^64 % 8 = 0
    omega
  have run := GetOp.returns_one enter kind
    (by rw [area, vec]; exact readerAccess access write aligned reader.byte)
    (by rw [vec]; exact fun _ => empty)
    (by rw [area, BitVec.add_assoc]; exact reader.cell.2.2)
    (by rw [area, cell]; exact reader.key.2)
    (by rw [BitVec.add_assoc]; exact reader.cell.1)
    (by rw [cell]; exact reader.key.1)
    (by rw [area]; exact reader.read) (by rw [area]; exact reader.write)
    align (by rw [link]; exact Guard.aligned_add ex.1 (by decide)) reader.exec
  obtain ⟨before, t, steps, _, step, ⟨ret, restored, keep, _⟩, next, code, ok, header⟩ := run
  rw [area] at keep
  rw [it] at next
  rw [dst] at code
  rw [vec] at header
  refine ⟨t, path.trans (steps.tail step), ret.trans link, ?_, keep, next, code, ok, header ?_⟩
  · simp (disch := decide) only [GetOp.Restored, put_apply, ↓reduceIte, link, kept] at restored ⊢
    exact restored
  · intro zero
    have h := congrArg BitVec.toNat zero
    have bound := access.1
    rw [BitVec.toNat_add] at h
    change ((r 2).toNat + 312) % 2^64 = 0 at h
    omega

end BtcLean.Impl.ISA.RV64.Eval
