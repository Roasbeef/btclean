import BtcLean.Impl.ISA.X86.ExecuteWireDeferBack

/-!
  # The x86-64 transaction encoder epilogue

  Checked claims:
  * The transaction encoder restores both saved error words and its caller.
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

/-- The transaction encoder restores both saved error words and its caller. -/
theorem wireDeferReturn (link : Word)
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (read : UserSpan p.readable sp 168) (top : r 4 = sp)
    (ret : readLE m (sp + 160) 8 = link) (canonical : link.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64TxEncodeBase + 348, r, f, m, fs⟩
      (fun t => t.pc = link ∧ t.regs 4 = sp + 168 ∧ t.regs 5 = readLE m (sp + 152) 8 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.mem = m ∧ t.regs 0 = readLE m (sp + 64) 8 ∧ t.regs 3 = readLE m (sp + 72) 8) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64TxEncodeBase
        btcdAMD64TxEncode.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd, zeroAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by erw [ret]; exact canonical, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
