import BtcLean.Impl.ISA.X86.ExecuteWireAmountCall

/-!
  # The x86-64 output script call

  Checked claims:
  * The successful amount return reloads the selected row and the actual script header.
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

/-- The amount success word selects the three script header loads.
The variable writer receives that exact slice and all caller arguments. -/
theorem wireOutputScript {row : Word}
    (mapped : Mapped btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf.size)
    (read : UserSpan p.readable sp 144)
    (data : UserSpan p.readable row 32)
    (push : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (ok : r 3 = 0) (input : readLE m (sp + 112) 8 = row) :
    CheckedArrives p ⟨btcdAMD64WriteTxOutBufBase + 109, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteVarBytesBufBase ∧ t.regs 4 = sp - 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 7 = readLE m (row + 8) 8 ∧ t.regs 6 = readLE m (row + 16) 8 ∧
      t.regs 8 = readLE m (row + 24) 8 ∧
      t.regs 0 = readLE m (sp + 88) 8 ∧ t.regs 3 = readLE m (sp + 96) 8 ∧
      t.regs 1 = ((readLE m (sp + 104) 4).truncate 32).zeroExtend 64 ∧
      t.regs 9 = readLE m (sp + 120) 8 ∧ t.regs 10 = readLE m (sp + 128) 8 ∧
      t.regs 11 = readLE m (sp + 136) 8 ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64WriteTxOutBufBase + 183)) := by
  x86_block mapped
  rw [ok, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, input]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot data (by decide),
    Spend.xSlot data (by decide), Spend.xSlot data (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), push, by dsimp only; decide,
    _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
