import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.NextOneAccess

/-!
  # The opcode tables of the Go tokenizer on x86-64

  The tokenizer looks up each opcode in two tables and tests the flag of the
  write barrier. All of them are inputs of the routines that read scripts.

  Checked claims:
  * The tables keep their contents during a routine.
  * The tokenizer may read the entry of every opcode.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.TokenizerImages

/-- The tables belong to the inputs and hold their initial values. -/
structure Opcodes (p : Permissions) (I : Word → Prop) (start : Memory) : Prop where
  /-- The pointer to the opcode table. -/
  slot : Span (fun x => p.readable x ∧ I x) btcdAMD64Slot 8
  /-- The opcode table. -/
  records : Span (fun x => p.readable x ∧ I x) btcdAMD64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span (fun x => p.readable x ∧ I x) btcdAMD64SuccessBase 256
  /-- The write barrier flag. -/
  barrier : Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4
  /-- The tables hold their initial values. -/
  live : LiveTables start btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The write barrier is off. -/
  off : readLE start btcdAMD64Barrier 4 = 0

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {start m : Memory}
  {g data : Word} {size : Nat}

/-- The tables still hold their initial values. -/
theorem Opcodes.now (h : Opcodes p I start) (f : GoFrame p H a g I start m) :
    LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase ∧
      readLE m btcdAMD64Barrier 4 = 0 := by
  refine ⟨?_, (f.read (h.barrier.mono fun _ r => r.2)).trans h.off⟩
  refine ⟨(f.read (h.slot.mono fun _ r => r.2)).trans h.live.1, fun op => ?_⟩
  obtain ⟨name, width, hit⟩ := h.live.2 op
  have small := op.toBitVec.isLt
  have index : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have place : record btcdAMD64OpcodesBase op =
      btcdAMD64OpcodesBase + BitVec.ofNat 64 (op.toBitVec.toNat * 32) := by
    rw [record, index, BitVec.ofNat_mul]
    rfl
  have row : Span I (record btcdAMD64OpcodesBase op) 32 := by
    rw [place]
    exact (h.records.field _ _ (by omega)).mono fun _ r => r.2
  refine ⟨?_, (f.read (row.field 24 8 (by decide))).trans width, ?_⟩
  · have first := f.same _ (row.2 0 (by decide))
    rw [show record btcdAMD64OpcodesBase op + BitVec.ofNat 64 0 = record btcdAMD64OpcodesBase op
      from BitVec.add_zero _] at first
    exact first.trans name
  rw [index]
  rw [index] at hit
  exact (f.same _ (h.hits.2 _ small).2).trans hit

/-- The tokenizer may read a script and the table entry of every opcode. -/
theorem Opcodes.lookup (h : Opcodes p I start) (user : Canonical p)
    (script : Span p.readable data size) (op : UInt8) : Next.LookupAccess p data size op ∧
      UserSpan p.readable (record btcdAMD64OpcodesBase op) 1 := by
  have bound := op.toBitVec.isLt
  have index : op.toBitVec.zeroExtend 64 = BitVec.ofNat 64 op.toBitVec.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  have place : record btcdAMD64OpcodesBase op =
      btcdAMD64OpcodesBase + BitVec.ofNat 64 (op.toBitVec.toNat * 32) := by
    rw [record, index, BitVec.ofNat_mul]
    rfl
  have rows : Span p.readable btcdAMD64OpcodesBase (256 * 32) := h.records.mono fun _ r => r.1
  have row : Span p.readable (record btcdAMD64OpcodesBase op) 32 := by
    rw [place]
    exact rows.field _ _ (by omega)
  refine ⟨⟨user.read (h.slot.mono fun _ r => r.1),
    user.read (by simpa using rows.field 0 1 (by decide)), user.read script,
    user.read (row.field 24 8 (by decide))⟩, user.read (by simpa using row.field 0 1 (by decide))⟩

end BtcLean.Impl.ISA.X86
