import BtcLean.Impl.ISA.X86.ExecuteStripNext
import BtcLean.Impl.ISA.X86.CmpSeparator

/-!
  # Testing the linked opcode against the saved separator

  Checked claims:
  * A non-separator token follows the actual unequal branch using the
    first byte of the published record and the saved byte 171.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem differentByte (a b : Word) (ne : a.truncate 8 ≠ b.truncate 8) :
    (!(a <<< 56 == b <<< 56)) = true := by
  have bits : some (a <<< 56 == b <<< 56) = some (a.truncate 8 == b.truncate 8) :=
    (cmpByteReg_flags a b).1
  rw [Option.some.inj bits, Bool.not_eq_true', beq_eq_false_iff_ne]
  exact ne

/-- The successful Next return leads to the unequal branch by inspecting
the actual opcode record, irrespective of its payload. -/
theorem stripTest {op : UInt8}
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (read : UserSpan p.readable sp 240) (top : r 4 = sp + 8)
    (yes : r 0 = 1) (recPtr : readLE m (sp + 128#64) 8 = record btcdAMD64OpcodesBase op)
    (access : UserSpan p.readable (record btcdAMD64OpcodesBase op) 1)
    (value : m (record btcdAMD64OpcodesBase op) = op.toBitVec)
    (target : readLE m (sp + 232#64) 1 = 171) (skip : op ≠ 171) :
    CheckedArrives p ⟨btcdAMD64RemoveOpcodeRawBase + 198, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveOpcodeRawBase + 421 ∧ t.mem = m ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs) := by
  x86_block mapped
  rw [yes, ite_eq_right (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, recPtr, target,
    show ∀ x : Word, x + 0 = x from BitVec.add_zero]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), access, ?_⟩
  rw [Btcd.RiscV.readByte, value]
  have diff := differentByte (op.toBitVec.zeroExtend 64) 171 (by
    intro eq
    apply skip
    apply UInt8.toBitVec_inj.mp
    simpa using eq)
  rw [ite_eq_left diff]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
