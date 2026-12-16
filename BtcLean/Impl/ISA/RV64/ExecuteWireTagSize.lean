import BtcLean.Impl.ISA.RV64.ExecuteWireTagSave

/-!
  # The RV64 UInt32 type selection

  Checked claims:
  * The size helper stores the two actual interface words in the caller frame.
  * Both the discriminator read and descriptor pointer select the UInt32 result.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The size helper preserves both parameters in their original order. -/
def sizeSaved (m : Memory) (sp typ ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 8) typ) (sp + 16) ptr

/-- Neither argument spill reaches the caller link or the upper frame. -/
theorem sizeSaved_frame (m : Memory) (sp typ ptr : Word) :
    Scan.Framed m (sizeSaved m sp typ ptr) (sp + 8) 16 := by
  intro a n gap
  have second := gap.storeField 8 8 (by decide)
  have first : DisjointRead (sp + 8) 8 a n := fun j hj => le_trans (by decide) (gap j hj)
  rw [BitVec.add_assoc] at second
  erw [sizeSaved, second.read_store, first.read_store]

/-- The actual UInt32 pointer and discriminator select the four-byte case. -/
theorem wireTagSize
    (mapped : Mapped btcdRV64BinaryDataSizeBase btcdRV64BinaryDataSize m)
    (ex : TextAccess p btcdRV64BinaryDataSizeBase btcdRV64BinaryDataSize.size)
    (safe : DisjointRead sp 24 btcdRV64BinaryDataSizeBase btcdRV64BinaryDataSize.size)
    (write : Span p.writable sp 24) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (typ : r 10 = btcdRV64Uint32TypeBase)
    (read : DataAccess p.readable (btcdRV64Uint32TypeBase + 16) 4)
    (gap : DisjointRead (sp + 8) 16 (btcdRV64Uint32TypeBase + 16) 4)
    (hash : readLE m (btcdRV64Uint32TypeBase + 16) 4 = 0x16d806e3) :
    CheckedArrives p ⟨btcdRV64BinaryDataSizeBase, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryDataSizeBase + 1074 ∧ t.regs 1 = r 1 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = sizeSaved m sp (r 10) (r 11)) := by
  rv_block mapped
  simp only [top, typ, BitVec.reduceAdd, store64]
  apply frameStore mapped safe write aligned (by decide) (by decide)
  intro saved
  rv_block saved
  simp only [top, BitVec.reduceAdd, store64]
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro saved
  rv_block saved
  rw [typ, ite_eq_right (by decide)]
  rv_block saved
  rw [typ]
  refine ⟨read, ?_⟩
  erw [sizeSaved_frame m sp btcdRV64Uint32TypeBase (r 11) _ _ gap, hash, ite_eq_right (by decide)]
  iterate 5 rv_block saved
  rw [typ, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
