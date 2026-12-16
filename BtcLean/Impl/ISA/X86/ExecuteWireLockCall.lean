import BtcLean.Impl.ISA.X86.ExecuteWireLockBytes

/-!
  # The final x86-64 transaction body call

  Checked claims:
  * The actual writer slot receives the four lock-time bytes and a return link to the epilogue.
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

/-- The writer receives the original receiver, scratch pointer and
measured capacity. The pushed return address points to the epilogue. -/
theorem wireLockCall {tab : Word}
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (read : UserSpan p.readable sp 184) (slot : UserSpan p.readable (tab + 24) 8)
    (write : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (table : readLE m (sp + 136) 8 = tab)
    (method : readLE m (tab + 24) 8 = btcdAMD64ShaWriteBase) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 736, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaWriteBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (sp + 144) 8 ∧ t.regs 3 = r 3 ∧
      t.regs 1 = 4 ∧ t.regs 7 = readLE m (sp + 176) 8 ∧
      t.regs 2 = btcdAMD64ShaWriteBase ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64TxEncodeBodyBase + 771)) := by
  x86_block mapped
  simp only [zeroAdd, top, table, method]
  exact ⟨Spend.xSlot read (by decide), slot, Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
