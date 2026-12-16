import BtcLean.Impl.ISA.RV64.ExecuteCompactStart

/-!
  # The RV64 CompactSize byte and halfword thresholds

  Checked claims:
  * Counts below 253 reach the one-byte store.
  * The remaining counts below 65536 reach the FD marker store.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- On an eight-byte buffer, the unsigned tests choose the exact
one-byte or three-byte store site for a bounded count. -/
theorem compactTest
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (width : (r 13).toNat < 2 ^ 16) (len : r 15 = 8) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 62, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase + (if (r 13).toNat < 253 then 74 else 120) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 16 = r 16 ∧ t.mem = m) := by
  rv_block mapped
  by_cases small : (r 13).toNat < 253
  · rw [ite_eq_right (by simp [small]), ite_eq_left small]
    rv_block mapped
    rw [ite_eq_right (by rw [len]; decide)]
    exact ⟨_, .refl, by repeat' constructor⟩
  rw [ite_eq_left (by simp; omega), ite_eq_right small]
  rv_block mapped
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  rw [ite_eq_right (by rw [len]; decide)]
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
