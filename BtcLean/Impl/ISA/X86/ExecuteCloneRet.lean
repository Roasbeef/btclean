import BtcLean.Impl.ISA.X86.ExecuteCloneResult
import BtcLean.Impl.ISA.X86.ExecuteConstructorRet

/-!
  # Returning the eight transaction fields

  Checked claims:
  * The linked loads, stack adjustment, pop and return
    transfer all fields to the signing caller.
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

/-- The eight reloaded fields return through the actual +148 link.
Both end fields use a 32-bit load and a zero extension. -/
theorem cloneRet
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (read : UserSpan p.readable sp 248) (top : r 4 = sp + 8)
    (ret : readLE m (sp + 240) 8 = btcdAMD64CalcSignatureHashBase + 148) :
    RunToRet (some p) ⟨btcdAMD64ShallowCopyTxBase + 858, r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64CalcSignatureHashBase + 148 ∧ t.regs 4 = sp + 248 ∧
        t.regs 5 = readLE m (sp + 232) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
        t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
        t.regs 0 = ((readLE m (sp + 72) 4).truncate 32).zeroExtend 64 ∧
        t.regs 3 = readLE m (sp + 80) 8 ∧ t.regs 1 = readLE m (sp + 88) 8 ∧
        t.regs 7 = readLE m (sp + 96) 8 ∧ t.regs 6 = readLE m (sp + 104) 8 ∧
        t.regs 8 = readLE m (sp + 112) 8 ∧ t.regs 9 = readLE m (sp + 120) 8 ∧
        t.regs 10 = ((readLE m (sp + 128) 4).truncate 32).zeroExtend 64) := by
  have access : Need (some p) (fun p =>
      UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by erw [ret]; decide, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
