import BtcLean.Impl.ISA.X86.ExecuteConstructorStep
import BtcLean.Impl.ISA.X86.ExecuteCloneActive

/-!
  # The twelve-word input move

  Checked claims:
  * Six vector stores and their individual source loads transfer each
    selected 96-byte transaction input into its unpublished location.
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

/-- The complete row is copied without advancing the index or
changing the caller registers used to publish its pointer. -/
theorem cloneRecord {src dst : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (apart : DisjointRead dst 96 src 96)
    (read : UserSpan p.readable src 96) (write : UserSpan p.writable dst 96)
    (fromAddr : r 9 = src) (toAddr : r 3 = dst) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 457, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 515 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.regs 1 = r 1 ∧
      t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧
      t.regs 3 = dst ∧ t.mem = copyFields m src dst 12) := by
  have safe := missesText write ex
  have img : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx
      (copyFields m src dst 0) := mapped
  iterate 6
    x86_block img
    simp only [zeroAdd, fromAddr, toAddr, BitVec.reduceAdd]
    apply copyRangeStep (k := 12) img safe apart read write (by decide) (by decide) (by decide)
      (copyFields_span _ _ _ _ 12 (by decide) (by decide))
    intro img
  exact ⟨(ex.2 515 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, toAddr, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
