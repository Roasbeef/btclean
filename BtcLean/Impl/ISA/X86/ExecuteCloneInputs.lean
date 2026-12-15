import BtcLean.Impl.ISA.X86.ExecuteCloneBlank

/-!
  # Setting the version and input slice in the local transaction

  Checked claims:
  * The measured stores use the original version, the return value
    of the first allocation, and its saved count twice.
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

/-- The helper copies the version and installs both input slice bounds. -/
def cloneInputMem (m : Memory) (sp tx : Word) : Memory :=
  let m₁ := storeLE 4 m (sp + 136) (((readLE m tx 4).truncate 32).zeroExtend 64)
  let m₂ := storeLE 8 m₁ (sp + 144) (readLE m (sp + 224) 8)
  let count := readLE m (sp + 64) 8
  storeLE 8 (storeLE 8 m₂ (sp + 152) count) (sp + 160) count

/-- The four writes leave the transaction pointer in DX and preserve the
second allocation result in AX. -/
theorem cloneInputs {tx : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256) (stack : UserSpan p.readable sp 256)
    (top : r 4 = sp + 8) (savedTx : readLE m (sp + 248#64) 8 = tx)
    (read : UserSpan p.readable tx 4) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 149, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 203 ∧ t.regs 2 = tx ∧
      t.regs 0 = r 0 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = cloneInputMem m sp tx) := by
  have add (x : Word) : x + 0 = x := BitVec.add_zero _
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, add, savedTx]
  refine ⟨Spend.xSlot stack (by decide), read, Spend.xSlot write (by decide), ?_⟩
  have version := mapped.afterStore 4 (((readLE m tx 4).truncate 32).zeroExtend 64)
    (safe.storeField 136 4 (by decide))
  x86_block version
  simp (disch := decide) only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field]
  refine ⟨Spend.xSlot stack (by decide), Spend.xSlot write (by decide), ?_⟩
  have table := version.afterStore 8 (readLE m (sp + 224) 8) (safe.storeField 144 8 (by decide))
  x86_block table
  simp (disch := decide) only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field]
  refine ⟨Spend.xSlot stack (by decide), Spend.xSlot write (by decide), ?_⟩
  have count := table.afterStore 8 (readLE m (sp + 64) 8) (safe.storeField 152 8 (by decide))
  x86_block count
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
