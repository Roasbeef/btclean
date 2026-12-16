import BtcLean.Impl.ISA.X86.ExecuteSigningAnyone

/-!
  # The one-input slice bounds

  Checked claims:
  * The linked checks use the actual input capacity and the
    receiver's original index before subtracting and scaling.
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

/-- The linked ANYONECANPAY path checks the end against capacity
and the start against the end before addressing the selected pointer. -/
theorem signingAnyoneBounds
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 304)
    (fit : (r 10 + 1).toNat ≤ (readLE m (sp + 96) 8).toNat)
    (order : (r 10).toNat < (r 10 + 1).toNat) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 534, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 574 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 3 = readLE m (sp + 80) 8 + 8 * r 10 ∧
      t.regs 2 = readLE m (sp + 96) 8 - r 10 ∧ t.mem = m) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [ite_eq_right (by simpa using fit)]
  x86_block mapped
  erw [ite_eq_right (by simpa using order)]
  x86_block mapped 574
  simp only [top, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceAdd, cloneScale]
  exact ⟨Spend.xSlot read (by decide), (ex.2 574 (by decide +kernel)).1, _, .refl,
    rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
