import BtcLean.Impl.ISA.X86.ExecuteCompactDispatch

/-!
  # The output writer continuation

  Checked claims:
  * The checked error test resumes the cursor after each successful output.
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

/-- The nil output result restores the table, transaction, count and
incremented index at the loop comparison. -/
theorem serializerOutputsBack
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (read : UserSpan p.readable sp 184)
    (top : r 4 = sp) (ok : r 0 = 0) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 679, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 611 ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = readLE m (sp + 128) 8 ∧ t.regs 11 = readLE m (sp + 96) 8 ∧
      t.regs 12 = readLE m (sp + 88) 8 ∧ t.regs 0 = readLE m (sp + 80) 8 + 1 ∧
      t.mem = m) := by
  x86_block mapped
  rw [ok, ite_eq_left (by decide)]
  x86_block mapped 611
  simp only [zeroAdd, top]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), by dsimp only; decide, _, .refl, rfl, top,
    by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
