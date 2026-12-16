import BtcLean.Impl.ISA.RV64.ExecuteCompactPrepare

/-!
  # The RV64 five-byte CompactSize selection

  Checked claims:
  * All three unsigned thresholds are checked against the measured count.
  * A nonempty scratch slice reaches the marker store.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The three size tests select the FE form for counts from 65536 through
4294967295. The scratch length excludes the empty-buffer branch. -/
theorem compactWideTest
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (lo : 2 ^ 16 ≤ (r 13).toNat) (hi : (r 13).toNat < 2 ^ 32) (len : r 15 = 8) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase + 62, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase + 192 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 16 = r 16 ∧ t.mem = m) := by
  rv_block mapped
  rw [ite_eq_left (by simp; omega)]
  rv_block mapped
  rw [ite_eq_left (by simp; omega)]
  rv_block mapped
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  rw [ite_eq_right (by rw [len]; decide)]
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
