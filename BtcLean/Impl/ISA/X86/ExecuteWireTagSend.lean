import BtcLean.Impl.ISA.X86.ExecuteWireTagRestore

/-!
  # The x86-64 method bytes at the SHA writer

  Checked claims:
  * The original interface and the granted slice reach the checked +215 link.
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

/-- The binary writer reloads the bounds, buffer, method table and
receiver. The +24 slot supplies the linked SHA target. -/
theorem wireTagSend
    (mapped : Mapped btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite m)
    (ex : UserSpan p.executable btcdAMD64BinaryWriteBase btcdAMD64BinaryWrite.size)
    (read : UserSpan p.readable sp 264)
    (cell : UserSpan p.readable (readLE m (sp + 216) 8 + 24) 8)
    (write : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp)
    (slot : readLE m (readLE m (sp + 216) 8 + 24) 8 = btcdAMD64ShaWriteBase) :
    CheckedArrives p ⟨btcdAMD64BinaryWriteBase + 177, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaWriteBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (sp + 224) 8 ∧ t.regs 3 = readLE m (sp + 192) 8 ∧
      t.regs 1 = readLE m (sp + 80) 8 ∧ t.regs 7 = readLE m (sp + 80) 8 ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64BinaryWriteBase + 215)) := by
  x86_block mapped
  simp only [zeroAdd, top, slot]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), cell, Spend.xSlot read (by decide),
    write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
