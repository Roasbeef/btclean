import BtcLean.Impl.ISA.RV64.ExecuteStripInvoke

/-!
  # The RV64 legacy separator test

  Checked claims:
  * Each nonseparator token returns to Next with the same receiver.
  * An exhausted tokenizer and null output return the saved input.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- A true tokenizer result loads the published opcode and skips
over a nonmatching record without changing the script. -/
theorem stripContinue {op : UInt8}
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (yes : r 10 = 1) (recPtr : readLE m (sp + 128) 8 = record btcdRV64OpcodesBase op)
    (access : DataAccess p.readable (record btcdRV64OpcodesBase op) 1)
    (value : m (record btcdRV64OpcodesBase op) = op.toBitVec)
    (target : readLE m (sp + 224) 1 = 171) (skip : op ≠ 171)
    (empty : readLE m (sp + 176) 8 = 0) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 172, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveOpcodeRawBase + 158 ∧ t.mem = m ∧ t.regs 2 = sp ∧
        t.regs 27 = r 27 ∧ t.regs 5 = sp + 88 ∧ t.regs 7 = 0) := by
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, recPtr, target, readByte, value]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), access,
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  have different : op.toBitVec.zeroExtend 64 ≠ 171 := by
    intro eq
    apply skip
    apply UInt8.toBitVec_inj.mp
    have bits := congrArg (BitVec.truncate 8) eq
    simpa using bits
  rw [ite_eq_left (bne_iff_ne.mpr different)]
  rv_block mapped
  rw [top, empty, ite_eq_right (by decide)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped 158
  rw [top]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, top, rfl, rfl, rfl⟩

/-- With no replacement buffer the exhausted loop returns exactly the
saved input pointer, length and capacity to the signing continuation. -/
theorem stripExit {ptr len : Word}
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (no : r 10 = 0) (empty : readLE m (sp + 176) 8 = 0)
    (link : readLE m sp 8 = btcdRV64CalcSignatureHashBase + 124)
    (data : readLE m (sp + 200) 8 = ptr)
    (size : readLE m (sp + 208) 8 = len) (cap : readLE m (sp + 216) 8 = 25) :
    RunToRet (some p) ⟨btcdRV64RemoveOpcodeRawBase + 172, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 124 ∧ t.mem = m ∧ t.regs 2 = sp + 192 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧ t.regs 11 = len ∧ t.regs 12 = 25) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64RemoveOpcodeRawBase
      btcdRV64RemoveOpcodeRaw.size) := Need.some.mpr ex
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [top, empty, ite_eq_left (by decide)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [top, data, size, cap, link]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩,
    by decide, trivial, rfl, trivial, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
