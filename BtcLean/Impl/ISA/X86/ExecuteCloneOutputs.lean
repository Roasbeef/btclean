import BtcLean.Impl.ISA.X86.ExecuteCloneInputs

/-!
  # Setting the output slice and locktime in the local transaction

  Checked claims:
  * The helper uses the second allocation and saved output count,
    then reads the locktime from the original transaction.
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

/-- The second table pointer and both bounds precede a 32-bit locktime. -/
def cloneOutputMem (m : Memory) (sp tx out : Word) : Memory :=
  let m₁ := storeLE 8 m (sp + 168) out
  let count := readLE m (sp + 56) 8
  let m₂ := storeLE 8 (storeLE 8 m₁ (sp + 176) count) (sp + 184) count
  storeLE 4 m₂ (sp + 192) (((readLE m (tx + 56) 4).truncate 32).zeroExtend 64)

/-- Installing the output pointer and count preserves the source of
the original locktime for the last store. -/
theorem cloneOutputs
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256) (stack : UserSpan p.readable sp 256)
    (top : r 4 = sp + 8)
    (read : UserSpan p.readable (r 2 + 56) 4)
    (gap : DisjointRead sp 256 (r 2 + 56) 4) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 203, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 242 ∧ t.regs 2 = r 2 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = cloneOutputMem m sp (r 2) (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have table := mapped.afterStore 8 (r 0) (safe.storeField 168 8 (by decide))
  x86_block table
  simp (disch := decide) only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field]
  refine ⟨Spend.xSlot stack (by decide), Spend.xSlot write (by decide), ?_⟩
  have len := table.afterStore 8 (readLE m (sp + 56) 8) (safe.storeField 176 8 (by decide))
  x86_block len
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have cap := len.afterStore 8 (readLE m (sp + 56) 8) (safe.storeField 184 8 (by decide))
  x86_block cap
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨read, Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold cloneOutputMem
  dsimp only
  congr 3
  erw [DisjointRead.read_store (gap.storeField 184 8 (by decide)),
    DisjointRead.read_store (gap.storeField 176 8 (by decide)),
    DisjointRead.read_store (gap.storeField 168 8 (by decide))]

end BtcLean.Impl.ISA.X86.Execute
