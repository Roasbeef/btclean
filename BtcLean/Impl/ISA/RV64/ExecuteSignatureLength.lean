import BtcLean.Impl.ISA.RV64.ExecutePolicyReturn

/-!
  # The RV64 DERSIG length branches

  The checker receives the DER body without its final hash type.
  The represented slice bound makes both signed comparisons exact.

  Checked claims:
  * Bit 6 selects the two length tests.
  * Bodies shorter than eight bytes and longer than seventy-two
    bytes reach their distinct error paths before any byte read.
  * The remaining lengths reach the first content check.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}

/-- DERSIG checks the exact prefix length against both DER limits and
branches to the measured short, long or content path without writing. -/
theorem signatureLength {n : Nat}
    (mapped : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase
      btcdRV64CheckSignatureEncoding.size)
    (enabled : (r 5 &&& 64 != 0) = true)
    (size : r 12 = word n) (small : n ≤ 520) :
    CheckedArrives p ⟨btcdRV64CheckSignatureEncodingBase + 46, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckSignatureEncodingBase +
        (if n < 8 then 1052 else if 72 < n then 998 else 90) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = r 5 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.mem = m) := by
  rv_block mapped
  rw [ite_eq_left enabled]
  rv_block mapped
  have lower : (r 12).toInt < (8 : Word).toInt ↔ n < 8 := by
    rw [size, word_signed (by omega), show (8 : Word).toInt = 8 from rfl]
    omega
  by_cases short : n < 8
  · rw [ite_eq_left (decide_eq_true (lower.mpr short)), ite_eq_left short]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by rw [decide_eq_true_eq, lower]; exact short), ite_eq_right short]
  rv_block mapped
  have upper : (72 : Word).toInt < (r 12).toInt ↔ 72 < n := by
    rw [size, word_signed (by omega), show (72 : Word).toInt = 72 from rfl]
    omega
  by_cases long : 72 < n
  · rw [ite_eq_left (decide_eq_true (upper.mpr long)), ite_eq_left long]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by rw [decide_eq_true_eq, upper]; exact long), ite_eq_right long]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
