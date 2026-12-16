import BtcLean.Impl.ISA.RV64.ExecuteSerializerInputsStart

/-!
  # The signed comparison before each base input

  Checked claims:
  * The active path carries both cursor words and the measured transaction.
  * Equality branches to the output count without a row lookup.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The cursor comparison uses the actual saved count before reading a slot. -/
theorem serializerInputsTest
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 316, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase +
        (if (r 8).toInt < (r 7).toInt then 320 else 362) ∧
      t.regs = r ∧ t.mem = m) := by
  rv_block mapped
  refine ⟨_, .refl, ?_, rfl, rfl⟩
  by_cases active : (r 8).toInt < (r 7).toInt
  · rw [ite_eq_right (by simpa using active), ite_eq_left active]; rfl
  rw [ite_eq_left (by simpa using active), ite_eq_right active]; rfl

end BtcLean.Impl.ISA.RV64.Execute
