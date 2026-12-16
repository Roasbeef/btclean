import BtcLean.Impl.ISA.X86.ExecuteWireTagBack

/-!
  # The x86-64 fast encoder return

  Checked claims:
  * The measured return address and saved base restore the enclosing caller frame.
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

/-- The checked return uses the saved caller BP and link.
The transaction and allocated word are unchanged in memory. -/
theorem wireTagRestore (link : Word)
    (mapped : Mapped btcdAMD64BinaryFastBase btcdAMD64BinaryFast m)
    (ex : UserSpan p.executable btcdAMD64BinaryFastBase btcdAMD64BinaryFast.size)
    (read : UserSpan p.readable sp 208) (top : r 4 = sp)
    (ret : readLE m (sp + 200) 8 = link)
    (canonical : link.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64BinaryFastBase + 1187, r, f, m, fs⟩
      (fun t => t.pc = link ∧ t.regs 4 = sp + 208 ∧ t.regs 5 = readLE m (sp + 192) 8 ∧
        t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
        t.mem = m) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64BinaryFastBase btcdAMD64BinaryFast.size) :=
    Need.some.mpr ex
  x86_block mapped
  x86_block mapped
  simp only [top, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by erw [ret]; exact canonical, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
