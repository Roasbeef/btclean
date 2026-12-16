import BtcLean.Impl.ISA.X86.ExecuteWireOutputScript

/-!
  # The x86-64 output writer return

  Checked claims:
  * The checked epilogue propagates both error words to the saved caller.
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

/-- The actual return carries the writer's two error words, restores
the stored BP and pops the earlier link without changing memory. -/
theorem wireOutputReturn (link : Word)
    (mapped : Mapped btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteTxOutBufBase btcdAMD64WriteTxOutBuf.size)
    (read : UserSpan p.readable sp 88) (top : r 4 = sp)
    (ret : readLE m (sp + 80) 8 = link) (canonical : link.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64WriteTxOutBufBase + 183, r, f, m, fs⟩
      (fun t => t.pc = link ∧ t.regs 4 = sp + 88 ∧ t.regs 5 = readLE m (sp + 72) 8 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.mem = m ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64WriteTxOutBufBase
        btcdAMD64WriteTxOutBuf.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by erw [ret]; exact canonical, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
