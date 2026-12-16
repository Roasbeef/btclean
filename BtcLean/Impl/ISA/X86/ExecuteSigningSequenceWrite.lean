import BtcLean.Impl.ISA.X86.ExecuteSigningSequenceInc

/-!
  # The sequence write in both modes

  Checked claims:
  * Only the four-byte sequence field changes at the guarded slot.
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

/-- Each active mode reads the working input count, checks the
unsigned index again and writes exactly four bytes at row offset 88. -/
theorem signingSequenceWrite (short : Bool) {dst : Word}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 304)
    (fit : (r 0).toNat < (readLE m (sp + 88) 8).toNat)
    (slot : UserSpan p.readable (readLE m (sp + 80) 8 + 8 * r 0) 8)
    (row : readLE m (readLE m (sp + 80) 8 + 8 * r 0) 8 = dst)
    (write : UserSpan p.writable dst 96) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + (if short then 911 else 846),
      r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + (if short then 937 else 872) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = r 0 ∧ t.regs 1 = r 1 ∧
      t.mem = storeLE 4 m (dst + 88) 0) := by
  cases short <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    x86_block mapped
    simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    erw [ite_eq_right (by simpa using fit)]
    x86_block mapped
    simp only [top, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceAdd, cloneScale]
    refine ⟨Spend.xSlot read (by decide), slot, ?_, by dsimp only; decide, _,
      .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · erw [row]
      exact write.field 88 4 (by decide)
    erw [row]

end BtcLean.Impl.ISA.X86.Execute
