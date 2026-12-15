import BtcLean.Impl.ISA.X86.ExecuteStripAgain

/-!
  # Returning the original slice at tokenizer exhaustion

  Checked claims:
  * A disabled output buffer causes a reload of all three saved
    input words before the real return to the signing caller.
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

/-- Exhaustion with no output buffer returns the original slice and restores BP. -/
theorem stripExit
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (read : UserSpan p.readable sp 240) (top : r 4 = sp + 8)
    (done : r 0 = 0) (empty : readLE m (sp + 176#64) 8 = 0)
    (link : readLE m (sp + 200#64) 8 = btcdAMD64CalcSignatureHashBase + 117) :
    RunToRet (some p)
      ⟨btcdAMD64RemoveOpcodeRawBase + 198, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 117 ∧ t.mem = m ∧
      t.regs 4 = sp + 208 ∧ t.regs 5 = readLE m (sp + 192) 8 ∧
      t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = readLE m (sp + 208) 8 ∧ t.regs 3 = readLE m (sp + 216) 8 ∧
      t.regs 1 = readLE m (sp + 224) 8) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64RemoveOpcodeRawBase
        btcdAMD64RemoveOpcodeRaw.size) := Need.some.mpr ex
  x86_block mapped
  rw [done, ite_eq_left (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, empty]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 5 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨by rw [link]; decide, link, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
