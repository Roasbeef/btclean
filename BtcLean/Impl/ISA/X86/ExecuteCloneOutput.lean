import BtcLean.Impl.ISA.X86.ExecuteCloneReserve

/-!
  # Requesting the copied output pointer table

  Checked claims:
  * The helper saves the input table pointer, reloads the transaction
    and uses its output length for both count arguments.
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

/-- The +122 link follows the input-table response, with the descriptor
selected by the linked instruction and the count at the original AX+40. -/
theorem cloneOutput {tx : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256) (stack : UserSpan p.readable sp 256)
    (top : r 4 = sp + 8) (savedTx : readLE m (sp + 248#64) 8 = tx)
    (read : UserSpan p.readable (tx + 40) 8)
    (gap : DisjointRead (sp + 224#64) 8 (tx + 40#64) 8) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 82, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MakeSliceBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 0x9e86c0 ∧ t.regs 3 = readLE m (tx + 40) 8 ∧
      t.regs 1 = readLE m (tx + 40) 8 ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 m (sp + 224) (r 0)) (sp + 56)
        (readLE m (tx + 40) 8)) sp (btcdAMD64ShallowCopyTxBase + 122)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have first := mapped.afterStore 8 (r 0) (safe.storeField 224 8 (by decide))
  x86_block first
  simp (disch := decide) only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field, savedTx]
  erw [DisjointRead.read_store gap]
  refine ⟨Spend.xSlot stack (by decide), read, Spend.xSlot write (by decide), ?_⟩
  have count := first.afterStore 8 (readLE m (tx + 40) 8) (safe.storeField 56 8 (by decide))
  x86_block count
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
