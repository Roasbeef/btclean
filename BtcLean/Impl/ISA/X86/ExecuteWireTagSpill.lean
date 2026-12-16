import BtcLean.Impl.ISA.X86.ExecuteWireTagSize

/-!
  # The x86-64 size helper arguments

  Checked claims:
  * Both words are spilled before the actual type is checked for nil.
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

/-- The helper saves the descriptor and value above the pushed link. -/
def tagSpilled (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 8) (r 0)) (sp + 16) (r 3)

/-- Both interface words are saved and the nonzero uint32 descriptor
selects the branch that loads its hash. -/
theorem wireTagSpill
    (mapped : Mapped btcdAMD64BinaryDataSizeBase btcdAMD64BinaryDataSize m)
    (ex : UserSpan p.executable btcdAMD64BinaryDataSizeBase btcdAMD64BinaryDataSize.size)
    (write : UserSpan p.writable sp 24) (top : r 4 = sp)
    (typ : r 0 = btcdAMD64Uint32TypeBase) :
    CheckedArrives p ⟨btcdAMD64BinaryDataSizeBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BinaryDataSizeBase + 19 ∧ t.regs = r ∧
      t.fsBase = fs ∧ t.mem = tagSpilled m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 0) (safe.storeField 8 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 3) (safe.storeField 16 8 (by decide))
  x86_block mapped
  rw [ite_eq_right (by rw [typ]; decide)]
  exact ⟨by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
