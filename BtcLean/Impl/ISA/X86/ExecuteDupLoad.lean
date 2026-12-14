import BtcLean.Impl.ISA.X86.ExecuteDupEntry

/-!
  # Loading the existing top slice in x86-64 DupN

  The loop checks the depth as a signed 32-bit value. The
  array bounds check and append use the full 64-bit depth.

  Checked claims:
  * For depth one through 1000, the checked top lookup loads the
    original pointer, length and capacity together.
  * The next slot fits in the backing array without growing it.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len cap : Word} {d slots : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- The first iteration reads all three words of the old top slice.
The append fits in the same array, including at depth 1000. -/
theorem dupLoad (mapped : Mapped btcdAMD64DupNBase btcdAMD64DupN m)
    (ex : UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size)
    (read : UserSpan p.readable vm 440)
    (item : UserSpan p.readable (StackPush.slot main d) 24)
    (head : SliceAt m (vm + 288) main (word (d + 1)) (word slots))
    (slice : SliceAt m (StackPush.slot main d) ptr len cap)
    (recv : r 0 = vm + 288) (one : r 1 = 1) (bound : d < 1000)
    (room : d + 1 < slots) (fits : slots < 2 ^ 63) :
    CheckedArrives p ⟨btcdAMD64DupNBase + 123, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DupNBase + 417 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 3 = r 3 ∧ t.regs 9 = ptr ∧ t.regs 10 = len ∧
      t.regs 2 = cap ∧ t.regs 11 = word (d + 1 + 1) ∧ t.regs 12 = main ∧ t.mem = m) := by
  have array : readLE m (vm + 288#64) 8 = main := by simpa using head.1
  have depth : readLE m (vm + 296#64) 8 = word (d + 1) := by simpa [BitVec.add_assoc] using head.2.1
  have capacity : readLE m (vm + 304#64) 8 = word slots := by
    simpa [BitVec.add_assoc] using head.2.2
  have signed : ((word (d + 1)).truncate 32).toInt = ↑(d + 1) := by
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have prev : word (d + 1) + -1 = word d := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have next : word (d + 1) + 1 = word (d + 1 + 1) := by
    rw [word, word, BitVec.ofNat_add (d + 1) 1]
    rfl
  x86_block mapped
  simp only [zeroAdd, recv, one, BitVec.reduceAdd, BitVec.reduceNeg, BitVec.add_assoc,
    depth, signed]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by simp)]
  x86_block mapped
  simp only [zeroAdd, BitVec.reduceAdd, show ∀ x : Word, x - 0 = x from BitVec.sub_zero,
    show BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64)))) = 0 by decide, prev]
  rw [ite_eq_right (above (by simp only [word, BitVec.toNat_ofNat]; omega))]
  x86_block mapped
  simp only [zeroAdd, recv, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [array, stackSlotAddress, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  iterate 3 refine ⟨Spend.xSlot item (by decide), ?_⟩
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, recv, array, depth, capacity, BitVec.add_assoc, BitVec.reduceAdd, next]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [word, BitVec.toNat_ofNat]
    omega)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, recv, rfl,
    (show readLE m (StackPush.slot main d) 8 = ptr by simpa using slice.1),
    slice.2.1, slice.2.2, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
