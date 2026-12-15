import BtcLean.Impl.ISA.X86.ExecuteCloneOutputTest

/-!
  # Publishing the new output row

  Checked claims:
  * The independently tested table bound permits publication.
  * The saved output index supplies the next test.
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

/-- The local table length and the second inactive barrier guard
the pointer at the original slot. CX advances from the saved index. -/
theorem cloneOutputPut {dst : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (top : r 4 = sp + 8) (stack : UserSpan p.readable sp 256)
    (fits : (r 12).toNat < (readLE m (sp + 176) 8).toNat)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (addr : readLE m (sp + 168#64) 8 + 8 * r 12 = dst) (write : UserSpan p.writable dst 8) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 742, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 640 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.regs 1 = r 12 + 1 ∧
      t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧
      t.mem = storeLE 8 m dst (r 8)) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot stack (by decide), ?_⟩
  rw [ite_eq_right (by simpa using fits)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot stack (by decide), barrier, ?_⟩
  erw [disabled]
  rw [ite_eq_left (by decide)]
  x86_block mapped 623
  simp only [zeroAdd, addZero, cloneScale, addr]
  refine ⟨write, ?_⟩
  have img := mapped.afterStore 8 (r 8) (missesText write ex)
  x86_block img 640
  simp only [zeroAdd]
  exact ⟨(ex.2 640 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
