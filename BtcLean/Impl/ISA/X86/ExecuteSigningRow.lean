import BtcLean.Impl.ISA.X86.ExecuteSigningChoose

/-!
  # Reading the copied input pointer

  Checked claims:
  * Both checked paths read the measured input length and
    use their own in-bounds index for the copied table.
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

/-- Either branch checks its unsigned index against the actual
working count, then reloads the corresponding row into CX. -/
theorem signingRow (selected : Bool)
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 304)
    (fit : (if selected then r 10 else r 0).toNat < (readLE m (sp + 88) 8).toNat)
    (slot : UserSpan p.readable (readLE m (sp + 80) 8 + 8 * (if selected then r 10 else r 0)) 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + (if selected then 314 else 377),
      r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + (if selected then 338 else 402) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.regs 10 = r 10 ∧
      t.regs 1 = readLE m (readLE m (sp + 80) 8 + 8 * (if selected then r 10 else r 0)) 8 ∧
      t.mem = m) := by
  cases selected <;> simp only [Bool.false_eq_true, ↓reduceIte] at fit slot ⊢
  all_goals
    x86_block mapped
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    rw [ite_eq_right (by simpa using fit)]
  · x86_block mapped 402
    simp only [top, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceAdd, cloneScale]
    exact ⟨Spend.xSlot read (by decide), slot, (ex.2 402 (by decide +kernel)).1, _,
      .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  x86_block mapped 338
  simp only [top, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceAdd, cloneScale]
  exact ⟨Spend.xSlot read (by decide), slot, (ex.2 338 (by decide +kernel)).1, _,
    .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
