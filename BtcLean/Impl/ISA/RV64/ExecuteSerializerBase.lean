import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionCall

/-!
  # The RV64 base encoding omits the witness marker

  Checked claims:
  * The nil writer error and the saved encoding word choose the base arm.
  * The caller saves a zero flag and reaches the count loads.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The writer returned no error. The encoder checks the mode, saves
the witness flag as zero and jumps over the marker write. -/
theorem serializerBase
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (read : Span p.readable sp 176) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (safe : DisjointRead (sp + 96) 8 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (write : Span p.writable sp 176)
    (ok : r 11 = 0) (mode : (readLE m (sp + 148) 4).truncate 32 = 1) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 136, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase + 234 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 m (sp + 96) 0) := by
  rv_block mapped
  rw [ok, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, serializerWord m (sp + 148), mode, ite_eq_left (by decide)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rv_block mapped
  simp only [top, BitVec.reduceAnd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have after := mapped.afterStore 8 0 safe
  rv_block after
  exact ⟨_, .refl, rfl, top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
