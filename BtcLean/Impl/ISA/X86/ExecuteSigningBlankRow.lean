import BtcLean.Impl.ISA.X86.ExecuteSigningBlankScript

/-!
  # The second output index check

  Checked claims:
  * The table slot is read again with the current count.
  * Both the amount and the script fit in a single 32-byte row.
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

/-- The second checked index bound precedes the reloaded table
and row pointer for the script part of the same output. -/
theorem signingBlankRow
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 304)
    (fit : (r 0).toNat < (readLE m (sp + 112) 8).toNat)
    (slot : UserSpan p.readable (readLE m (sp + 104) 8 + 8 * r 0) 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 771, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 790 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = r 0 ∧
      t.regs 1 = readLE m (readLE m (sp + 104) 8 + 8 * r 0) 8 ∧ t.mem = m) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [ite_eq_right (by simpa using fit)]
  x86_block mapped 790
  simp only [top, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceAdd, cloneScale]
  exact ⟨Spend.xSlot read (by decide), slot, (ex.2 790 (by decide +kernel)).1,
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- These four stores write minus one and clear the complete script slice. -/
def blankRow (m : Memory) (dst : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m dst (-1)) (dst + 16) 0) (dst + 24) 0)
    (dst + 8) 0

/-- Only the addressed output record changes. -/
theorem blankRow_frame {dst : Word} : Framed m (blankRow m dst) dst 32 := by
  unfold blankRow
  iterate 3 apply Framed.write (by decide)
  intro x k gap
  have low := gap.storeField 0 8 (by decide)
  rw [BitVec.add_zero] at low
  exact low.read_store ..

end BtcLean.Impl.ISA.X86.Execute
