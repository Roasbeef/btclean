import BtcLean.Impl.ISA.X86.ExecuteCompactCall

/-!
  # The three CompactSize return sites

  Checked claims:
  * Each actual epilogue restores the parent pointer and forwards the writer error pair.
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

/-- The writer's error pair passes through each of the three real
return blocks, together with the caller's stack, BP and thread. -/
theorem compactReturn (value link : Word)
    (mapped : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf.size)
    (read : UserSpan p.readable sp 48) (top : r 4 = sp)
    (ret : readLE m (sp + 40) 8 = link) (canonical : link.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨compactLink value, r, f, m, fs⟩
      (fun t => t.pc = link ∧ t.regs 4 = sp + 48 ∧
        t.regs 5 = readLE m (sp + 32) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
        t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
        t.regs 0 = r 3 ∧ t.regs 3 = r 1) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64WriteVarIntBufBase
        btcdAMD64WriteVarIntBuf.size) := Need.some.mpr ex
  unfold compactLink compactSite
  split
  · x86_block mapped
    simp only [top, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      by erw [ret]; exact canonical, ret, by repeat' constructor⟩
  split
  all_goals
    x86_block mapped
    simp only [top, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      by erw [ret]; exact canonical, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
