import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputsTest

/-!
  # Restoring both RV64 output cursors

  Checked claims:
  * A nil return advances the pointer and the index by their own strides.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The nil output writer result takes the back edge. The encoder recovers
the saved slot pointer and index before incrementing them. -/
theorem serializerOutputsBack
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (read : Span p.readable sp 176) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (ok : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 464, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase + 430 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = readLE m (sp + 120) 8 ∧ t.regs 7 = readLE m (sp + 88) 8 ∧
      t.regs 6 = readLE m (sp + 104) 8 + 8 ∧ t.regs 8 = readLE m (sp + 80) 8 + 1 ∧
      t.mem = m) := by
  rv_block mapped
  rw [ok, ite_eq_left (by decide)]
  rv_block mapped 430
  rw [top]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl, rfl, top,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
