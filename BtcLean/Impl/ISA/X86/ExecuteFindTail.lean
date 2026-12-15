import BtcLean.Impl.ISA.X86.ExecuteFindDone

/-!
  # The empty terminal suffix in the x86-64 scanner

  Checked claims:
  * A cut at the script end leaves no bytes to append and needs no growth.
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

/-- At the terminal cut both slice bounds hold. The masked source
is the script start, and the output keeps its exact length. -/
theorem findTail (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (read : UserSpan p.readable sp 176) (top : r 4 = sp + 8)
    (pos : readLE m (sp + 72#64) 8 = 25) (size : readLE m (sp + 144#64) 8 = 25)
    (length : readLE m (sp + 56#64) 8 = word n) (room : n ≤ 25)
    (count : readLE m (sp + 96#64) 8 = 0) (cap : readLE m (sp + 152#64) 8 = 25)
    (script : readLE m (sp + 136#64) 8 = 0x9000)
    (limit : readLE m (sp + 64#64) 8 = 25) (dest : readLE m (sp + 104#64) 8 = ptr) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 552, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase + 674 ∧ t.mem = m ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = ptr ∧ t.regs 1 = 25 ∧ t.regs 2 = word n ∧
      t.regs 3 = word n ∧ t.regs 7 = 0 ∧ t.regs 8 = 0x9000) := by
  have len : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, pos, size]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, length, count, cap, script, limit]
  iterate 5 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by simp [len]; omega)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, dest]
  exact ⟨Spend.xSlot read (by decide), by dsimp only; decide, _, .refl, rfl, rfl, top,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.add_zero _, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
