import BtcLean.Impl.ISA.X86.ExecuteCloneClear

/-!
  # Requesting the copied input pointer table

  Checked claims:
  * The measured makeslice call uses the actual stored input count for
    both length and capacity, with its original descriptor and +82 link.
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

/-- The first allocation request comes from the count at AX+16. -/
theorem cloneReserve
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256) (read : UserSpan p.readable (r 0 + 16) 8)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 58, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MakeSliceBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = 0x9e8660 ∧ t.regs 3 = readLE m (r 0 + 16) 8 ∧
      t.regs 1 = readLE m (r 0 + 16) 8 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 64) (readLE m (r 0 + 16) 8)) sp
        (btcdAMD64ShallowCopyTxBase + 82)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨read, Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (readLE m (r 0 + 16) 8) (safe.storeField 64 8 (by decide))
  x86_block saved
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
