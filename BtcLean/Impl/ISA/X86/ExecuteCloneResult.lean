import BtcLean.Impl.ISA.X86.ExecuteCloneOutputCopy
import BtcLean.Impl.ISA.X86.ExecuteCloneRecord

/-!
  # Copying the completed local to the result area

  Checked claims:
  * Four checked vector loads and stores copy the 64-byte header
    to the adjacent result area before the register reloads.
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

/-- The linked epilogue selects the adjacent disjoint source
and destination areas within the current helper activation. -/
theorem cloneResultStart
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 807, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 820 ∧
      t.regs 4 = sp + 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.regs 2 = sp + 72 ∧ t.regs 11 = sp + 136 ∧ t.mem = m) := by
  x86_block mapped 820
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨(ex.2 820 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The four moves copy every header word into the result area
while leaving the stack, thread and reserved vector unchanged. -/
theorem cloneResult {src dst : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (apart : DisjointRead dst 64 src 64)
    (read : UserSpan p.readable src 64) (write : UserSpan p.writable dst 64)
    (fromAddr : r 11 = src) (toAddr : r 2 = dst) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 820, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 858 ∧
      t.regs 4 = r 4 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧ t.mem = copyFields m src dst 8) := by
  have safe := missesText write ex
  have img : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx
      (copyFields m src dst 0) := mapped
  iterate 4
    x86_block img
    simp only [zeroAdd, fromAddr, toAddr, BitVec.reduceAdd]
    apply copyRangeStep (k := 8) img safe apart read write (by decide) (by decide) (by decide)
      (copyFields_span _ _ _ _ 8 (by decide) (by decide))
    intro img
  exact ⟨(ex.2 858 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
