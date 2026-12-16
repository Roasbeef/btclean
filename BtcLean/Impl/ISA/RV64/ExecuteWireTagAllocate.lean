import BtcLean.Impl.ISA.RV64.ExecuteWireTagSave

/-!
  # The RV64 binary writer requests a short byte slice

  Checked claims:
  * The measured nonzero size and nil byte-slice pointer select the allocation path.
  * Both new bounds use the same count and the call names the actual byte descriptor.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The four-byte size and nil byte pointer select the checked call to makeslice. -/
theorem wireTagAllocate
    (mapped : Mapped btcdRV64BinaryWriteBase btcdRV64BinaryWrite m)
    (ex : TextAccess p btcdRV64BinaryWriteBase btcdRV64BinaryWrite.size)
    (safe : DisjointRead sp 208 btcdRV64BinaryWriteBase btcdRV64BinaryWrite.size)
    (write : Span p.writable sp 208) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (size : r 10 = 4) (nil : r 11 = 0) :
    CheckedArrives p ⟨btcdRV64BinaryWriteBase + 72, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceBase ∧ t.regs 1 = btcdRV64BinaryWriteBase + 98 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ByteTypeBase ∧
      t.regs 11 = 4 ∧ t.regs 12 = 4 ∧ t.mem = storeLE 8 m (sp + 88) 4) := by
  rv_block mapped
  rw [size, ite_eq_right (by decide)]
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  simp only [top, size, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 4 (safe.storeField 88 8 (by decide))
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, size, size, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
