import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputsSave
import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputsBack

/-!
  # The two RV64 encoder cursor saves

  Checked claims:
  * The encoder records its index and table pointer on either side of the count and flag.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- Both table loops use the same two cursor slots. The output loop
saves the live output index and address before reading its row. -/
theorem serializerOutputsSave
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (safe : DisjointRead sp 176 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (write : Span p.writable sp 176) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 434, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase + 438 ∧ t.regs = r ∧
      t.mem = inputCursors m sp (r 8) (r 6)) := by
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have first := mapped.afterStore 8 (r 8) (safe.storeField 80 8 (by decide))
  rv_block first
  rw [top]
  exact ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
