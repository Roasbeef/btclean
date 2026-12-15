import BtcLean.Impl.ISA.X86.ExecuteFindCompare

/-!
  # The x86-64 caller reads the result of the prefix test

  Checked claims:
  * After comparison the caller reloads the operand widths, cut
    and change flag. A match advances the cursor by the full
    pattern width and a miss goes to the opcode reader.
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

/-- Resuming at +466 restores the original script and pattern
widths, current cursor and saved change flag, preserving AL. -/
theorem findReload (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (read : UserSpan p.readable sp 176) (top : r 4 = sp + 8)
    (width : readLE m (sp + 168#64) 8 = word n)
    (len : readLE m (sp + 144#64) 8 = 25)
    (pos : readLE m (sp + 72#64) 8 = word idx)
    (bit : readLE m (sp + 55#64) 1 = flag) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 466, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase + 498 ∧ t.mem = m ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = r 0 ∧ t.regs 2 = word n ∧ t.regs 3 = 25 ∧
      t.regs 7 = word idx ∧ t.regs 8 = flag) := by
  x86_block mapped 498
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, width, len, pos, bit]
  iterate 5 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- AL chooses the next opcode read on a miss, or a new prefix
test with an increased cursor and a set deletion flag on a hit. -/
theorem findCompared (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (top : r 4 = sp + 8) (width : r 2 = word n)
    (len : r 3 = 25) (pos : r 7 = word idx)
    (bit : (r 0).truncate 8 = 0 ∨ (r 0).truncate 8 = 1) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 498, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      (((r 0).truncate 8 = 0 ∧ t.pc = btcdAMD64FindAndDeleteBase + 506 ∧
        t.regs 3 = 25 ∧ t.regs 7 = word idx) ∨
       ((r 0).truncate 8 = 1 ∧ t.pc = btcdAMD64FindAndDeleteBase + 356 ∧
        t.regs 2 = word n ∧ t.regs 6 = 25 ∧ t.regs 7 = word (idx + n) ∧
        t.regs 8 = 1))) := by
  x86_block mapped
  rcases bit with no | yes
  · rw [ite_eq_right (by rw [no]; decide)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl,
      rfl, rfl, .inl ⟨no, rfl, len, pos⟩⟩
  rw [ite_eq_left (by rw [yes]; decide)]
  x86_block mapped 356
  refine ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl,
    .inr ⟨yes, rfl, width, len, ?_, rfl⟩⟩
  change r 7 + r 2 = word (idx + n)
  rw [pos, width, word, word, word, BitVec.ofNat_add]

end BtcLean.Impl.ISA.X86.Execute
