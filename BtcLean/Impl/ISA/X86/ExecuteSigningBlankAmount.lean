import BtcLean.Impl.ISA.X86.ExecuteSigningLimit

/-!
  # The SINGLE output cursor

  Checked claims:
  * An earlier row receives amount minus one after its bound check.
  * Equality reaches the sequence pass without reading another row.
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

/-- Equality at the selected index completes the blank prefix.
The caller reloads the input count for the sequence edits. -/
theorem signingBlankExit
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 304) (top : r 4 = sp + 8)
    (done : r 0 = r 10) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 736, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 832 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = 0 ∧ t.regs 1 = readLE m (sp + 88) 8 ∧
      t.mem = m) := by
  x86_block mapped
  rw [ite_eq_left (by simp [done])]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot read (by decide), (ex.2 832 (by decide +kernel)).1, _, .refl,
    rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each earlier row passes the checked slice guard before the first
indexed load installs the blank amount. -/
theorem signingBlankAmount {dst : Word}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 304) (top : r 4 = sp + 8)
    (active : (r 0).toInt < (r 10).toInt)
    (fit : (r 0).toNat < (readLE m (sp + 112) 8).toNat)
    (slot : UserSpan p.readable (readLE m (sp + 104) 8 + 8 * r 0) 8)
    (row : readLE m (readLE m (sp + 104) 8 + 8 * r 0) 8 = dst)
    (write : UserSpan p.writable dst 32) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 736, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 771 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = r 0 ∧
      t.mem = storeLE 8 m dst (-1)) := by
  x86_block mapped
  rw [ite_eq_right (by simpa using active)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [ite_eq_right (by simpa using fit)]
  x86_block mapped
  simp only [top, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceAdd, cloneScale]
  refine ⟨Spend.xSlot read (by decide), slot, ?_, (ex.2 771 (by decide +kernel)).1,
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · erw [row]
    simpa using write.field 0 8 (by decide)
  erw [row]

end BtcLean.Impl.ISA.X86.Execute
