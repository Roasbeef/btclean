import BtcLean.Impl.ISA.X86.ExecuteCloneAfter

/-!
  # Entering the output copy loop

  Checked claims:
  * The checked response reloads the output pointer table and both
    lengths, then starts testing the output cursor at zero.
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

/-- After +598 the helper restores the original transaction from
its own spill slot before reading the output slice. -/
theorem cloneTestRows {tx : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (top : r 4 = sp + 8) (stack : UserSpan p.readable sp 256)
    (saved : readLE m (sp + 248#64) 8 = tx) (read : UserSpan p.readable tx 64) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 598, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 640 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.regs 6 = readLE m (tx + 32) 8 ∧ t.regs 2 = readLE m (tx + 40) 8 ∧
      t.regs 7 = readLE m (sp + 32) 8 ∧ t.regs 1 = 0 ∧ t.mem = m) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, saved]
  refine ⟨Spend.xSlot stack (by decide), read.field 32 8 (by decide),
    read.field 40 8 (by decide), Spend.xSlot stack (by decide),
    (ex.2 640 (by decide +kernel)).1, _, .refl, ?_⟩
  repeat' first | exact top | rfl | constructor

/-- At the source count the output test branches to the final local copy. -/
theorem cloneOutputDone
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (done : r 1 = r 2) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 640, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 807 ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  rw [done, ite_eq_left (by simp)]
  exact ⟨(ex.2 807 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
