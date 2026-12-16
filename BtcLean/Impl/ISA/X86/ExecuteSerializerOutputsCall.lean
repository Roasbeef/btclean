import BtcLean.Impl.ISA.X86.ExecuteCloneActive
import BtcLean.Impl.ISA.X86.ExecuteSerializerOutputsSave
import BtcLean.Impl.ISA.X86.ExecuteSerializerOutputsStart
import BtcLean.Impl.ISA.X86.ExecuteSerializerOutputsBack

/-!
  # The x86-64 transaction output writer call

  Checked claims:
  * The selected table entry, protocol, version, writer and buffer reach the linked helper.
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

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The call passes the indexed output, both 32-bit words and the full
scratch slice. It stacks the actual return address at the loop test. -/
theorem serializerOutputsCall
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (read : UserSpan p.readable sp 184)
    (slot : UserSpan p.readable (r 11 + 8 * r 0) 8) (version : UserSpan p.readable (r 2) 4)
    (push : UserSpan p.writable (sp - 8) 8) (top : r 4 = sp) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 621, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteTxOutBufBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 6 = readLE m (r 11 + 8 * r 0) 8 ∧
      t.regs 7 = ((readLE m (r 2) 4).truncate 32).zeroExtend 64 ∧
      t.regs 0 = readLE m (sp + 136) 8 ∧ t.regs 3 = readLE m (sp + 144) 8 ∧
      t.regs 1 = ((readLE m (sp + 152) 4).truncate 32).zeroExtend 64 ∧
      t.regs 8 = readLE m (sp + 160) 8 ∧ t.regs 9 = readLE m (sp + 168) 8 ∧
      t.regs 10 = readLE m (sp + 176) 8 ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64TxEncodeBodyBase + 679)) := by
  x86_block mapped
  simp only [top, zeroAdd, addZero, cloneScale]
  exact ⟨slot, version, Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), push, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
