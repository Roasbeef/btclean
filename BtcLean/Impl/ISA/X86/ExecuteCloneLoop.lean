import BtcLean.Impl.ISA.X86.ExecuteCloneRequest

/-!
  # Starting the copied input vector

  Checked claims:
  * The helper saves the record pointer, reloads the source table
    and input count and begins at the first slot.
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

/-- The input loop retains the record allocation, the source table
and its length in the helper's live slots. -/
def cloneLoopMem (m : Memory) (sp tx rows : Word) : Memory :=
  let saved := storeLE 8 m (sp + 224) rows
  let table := storeLE 8 saved (sp + 216) (readLE m (tx + 8) 8)
  storeLE 8 table (sp + 64) (readLE m (tx + 16) 8)

/-- The first loop test has cursor zero and the original transaction
input count, and the allocated record pointer is still in AX. -/
theorem cloneLoop {tx : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256) (stack : UserSpan p.readable sp 256)
    (top : r 4 = sp + 8)
    (savedTx : readLE m (sp + 248#64) 8 = tx)
    (read : UserSpan p.readable tx 64) (gap : DisjointRead sp 256 tx 64) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 266, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 320 ∧ t.regs 2 = tx ∧
      t.regs 1 = 0 ∧ t.regs 7 = readLE m (tx + 16) 8 ∧
      t.regs 6 = readLE m (tx + 8) 8 ∧ t.regs 8 = readLE m (sp + 40) 8 ∧
      t.regs 0 = r 0 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = cloneLoopMem m sp tx (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have first := mapped.afterStore 8 (r 0) (safe.storeField 224 8 (by decide))
  x86_block first
  simp (disch := decide) only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field, savedTx]
  have data : DisjointRead (sp + 224#64) 8 (tx + 8) 8 :=
    (gap.storeField 224 8 (by decide)).field 8 8 (by decide)
  rw [data.read_store]
  refine ⟨Spend.xSlot stack (by decide), read.field 8 8 (by decide),
    Spend.xSlot write (by decide), ?_⟩
  have second := first.afterStore 8 (readLE m (tx + 8) 8) (safe.storeField 216 8 (by decide))
  x86_block second
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  have n : DisjointRead (sp + 216#64) 8 (tx + 16) 8 :=
    (gap.storeField 216 8 (by decide)).field 16 8 (by decide)
  have n' : DisjointRead (sp + 224#64) 8 (tx + 16) 8 :=
    (gap.storeField 224 8 (by decide)).field 16 8 (by decide)
  rw [n.read_store, n'.read_store]
  refine ⟨read.field 16 8 (by decide), Spend.xSlot write (by decide), ?_⟩
  have third := second.afterStore 8 (readLE m (tx + 16) 8) (safe.storeField 64 8 (by decide))
  x86_block third
  simp (disch := decide) only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field]
  exact ⟨Spend.xSlot stack (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
