import BtcLean.Impl.ISA.X86.ExecuteFindEmit

/-!
  # The x86-64 terminal deletion test

  Checked claims:
  * The saved flag selects the original script or the final append.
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

/-- The linked zero test chooses the original script on a miss and
the final suffix append on a hit. -/
theorem findDone (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (read : UserSpan p.readable sp 176) (top : r 4 = sp + 8)
    {changed : Bool} (bit : readLE m (sp + 55#64) 1 = if changed then 1 else 0) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 536, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase + (if changed then 552 else 724) ∧
      t.mem = m ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, bit]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [ite_eq_left (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
