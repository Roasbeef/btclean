import BtcLean.Impl.ISA.X86.ExecuteFindTest

/-!
  # The x86-64 comparison call for a fitting pattern

  Checked claims:
  * Both slice bounds succeed and the masked pointer names
    the queried start of the original program.
  * The real CALL forwards that slice and the complete pattern.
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

/-- A positive fitting pattern never uses the one-past-the-end
pointer mask, so the effective address has the exact cursor. -/
theorem findOffset (bound : idx < 25) :
    (word idx - 25).sshiftRight 63 &&& word idx = word idx := by
  have test : ∀ i : Fin 25, (word i.val - 25).sshiftRight 63 &&& word i.val =
      word i.val := by decide +kernel
  exact test ⟨idx, bound⟩

/-- Both unsigned slice guards succeed. The actual CALL pushes the
+466 link with the pattern pointer and width from the saved arguments. -/
theorem findCompare (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (read : UserSpan p.readable sp 176) (write : UserSpan p.writable sp 8)
    (top : r 4 = sp + 8) (width : r 2 = word n) (pos : r 7 = word idx)
    (program : readLE m (sp + 136#64) 8 = 0x9000) (cap : readLE m (sp + 152#64) 8 = 25)
    (pattern : readLE m (sp + 160#64) 8 = ptr)
    (positive : 0 < n) (fit : idx + n ≤ 25) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 386, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemEqualBase ∧
      t.mem = storeLE 8 m sp (btcdAMD64FindAndDeleteBase + 466) ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = 0x9000 + word idx ∧ t.regs 3 = ptr ∧ t.regs 1 = word n) := by
  have add (x : Word) : x + 0 = x := BitVec.add_zero x
  have total : (word n + word idx).toNat = n + idx := by
    rw [word, word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have index : (word idx).toNat = idx := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  x86_block mapped
  simp only [top, width, pos, zeroAdd, add, BitVec.add_assoc, BitVec.reduceAdd, cap, total]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by simp; omega)]
  x86_block mapped
  simp only [pos, index, total]
  rw [ite_eq_right (by simp; omega)]
  x86_block mapped
  simp only [top, pos, zeroAdd, add, BitVec.add_assoc, BitVec.reduceAdd, program, pattern,
    findOffset (show idx < 25 by omega), BitVec.add_sub_cancel]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), write,
    by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, width⟩

end BtcLean.Impl.ISA.X86.Execute
