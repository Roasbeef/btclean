import BtcLean.Impl.ISA.X86.ExecuteCloneOutput

/-!
  # Clearing the second local transaction header

  Checked claims:
  * Four checked vector stores clear exactly 64 bytes.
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

/-- The four stores initialize the second transaction header. -/
def cloneBlankMem (m : Memory) (sp : Word) : Memory :=
  clearPair (clearPair (clearPair (clearPair m sp 136) sp 152) sp 168) sp 184

/-- The second stores set up the local pointer and stay
entirely within the linked frame. -/
theorem cloneBlank
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable sp 256) (top : r 4 = sp + 8)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 122, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 149 ∧ t.mem = cloneBlankMem m sp ∧
      t.regs = put r 2 (sp + 136) ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m0 := (mapped.afterStore 8 0 (safe.storeField 136 8 (by decide))).afterStore
    8 0 (safe.storeField 144 8 (by decide))
  x86_block m0
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := (m0.afterStore 8 0 (safe.storeField 152 8 (by decide))).afterStore
    8 0 (safe.storeField 160 8 (by decide))
  x86_block m1
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := (m1.afterStore 8 0 (safe.storeField 168 8 (by decide))).afterStore
    8 0 (safe.storeField 176 8 (by decide))
  x86_block m2
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
