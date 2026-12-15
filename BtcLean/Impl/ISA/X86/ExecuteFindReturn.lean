import BtcLean.Impl.ISA.X86.ExecuteFindPublish

/-!
  # The two x86-64 deletion epilogues

  Checked claims:
  * Both real returns consume the original linked call and the chosen words.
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

variable {idx n : Nat} {flag : Word}

variable {cut len : Nat}

/-- Both actual epilogues restore BP and consume the removal caller's
link. The flag selects the three original or three saved result words. -/
theorem findReturn (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (read : UserSpan p.readable sp 176) (top : r 4 = sp + 8)
    (ret : readLE m (sp + 128#64) 8 = btcdAMD64RemoveSignatureBase + 77)
    (changed : Bool) :
    RunToRet (some p)
      ⟨btcdAMD64FindAndDeleteBase + (if changed then 703 else 724), r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveSignatureBase + 77 ∧ t.regs 4 = sp + 136 ∧
      t.regs 5 = readLE m (sp + 120) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = readLE m (sp + if changed then 112 else 136) 8 ∧
      t.regs 3 = readLE m (sp + if changed then 88 else 144) 8 ∧
      t.regs 1 = readLE m (sp + if changed then 96 else 152) 8) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64FindAndDeleteBase
        btcdAMD64FindAndDelete.size) := Need.some.mpr ex
  cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    x86_block mapped
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      by rw [ret]; decide, ret, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
