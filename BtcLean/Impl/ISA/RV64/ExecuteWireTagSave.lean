import BtcLean.Impl.ISA.RV64.ExecuteWireTagReturn
import BtcLean.Impl.ISA.BinaryWriterImages

/-!
  # The guarded RV64 binary writer

  Checked claims:
  * The prologue saves its own link and six argument words before the size query.
  * The linked helper gets the original type and pointer with return address +72.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The six saved interface words start above the local frame.
The original callback link is separately saved at offset zero. -/
def tagSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 232) (r 12)
  let m := storeLE 8 m (sp + 216) (r 10)
  let m := storeLE 8 m (sp + 224) (r 11)
  let m := storeLE 8 m (sp + 256) (r 15)
  let m := storeLE 8 m (sp + 248) (r 14)
  storeLE 8 m (sp + 240) (r 13)

/-- The binary writer touches no bytes outside its stack and argument area. -/
theorem tagSaved_frame : Scan.Framed m (tagSaved m sp r) sp 264 := by
  unfold tagSaved
  iterate 7 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Both link saves and the six argument stores precede the measured size helper call. -/
theorem wireTagSave
    (mapped : Mapped btcdRV64BinaryWriteBase btcdRV64BinaryWrite m)
    (ex : TextAccess p btcdRV64BinaryWriteBase btcdRV64BinaryWrite.size)
    (safe : DisjointRead sp 264 btcdRV64BinaryWriteBase btcdRV64BinaryWrite.size)
    (write : Span p.writable sp 264) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 208) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2 + -80).toNat) :
    CheckedArrives p ⟨btcdRV64BinaryWriteBase, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryDataSizeBase ∧ t.regs 1 = btcdRV64BinaryWriteBase + 72 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 14 ∧ t.regs 11 = r 15 ∧
      t.mem = tagSaved m sp r) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  iterate 6
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
