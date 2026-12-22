import BtcLean.Impl.ISA.X86.ExecuteEncodingCheck

/-!
  # The x86-64 DERSIG length branches

  The checker receives the DER body without its final hash type.
  The represented slice bound makes both signed comparisons exact.

  Checked claims:
  * Bit 6 selects the two length tests.
  * Bodies shorter than eight bytes and longer than seventy-two
    bytes reach their distinct error paths before any byte read.
  * The remaining lengths reach the first content check.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- DERSIG checks the exact prefix length against both DER limits and
branches to the measured short, long or content path without writing. -/
theorem signatureLength {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (enabled : (r 2).getLsbD 6 = true)
    (size : r 1 = word n) (small : n ≤ 520) :
    CheckedArrives p ⟨btcdAMD64CheckSignatureEncodingBase + 25, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckSignatureEncodingBase +
        (if n < 8 then 1249 else if 72 < n then 1185 else 74) ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  rw [ite_eq_left enabled]
  x86_block mapped
  have lower : (r 1).toInt < (8 : Word).toInt ↔ n < 8 := by
    rw [size, word_signed (by omega), show (8 : Word).toInt = 8 from rfl]
    omega
  by_cases short : n < 8
  · rw [ite_eq_left (decide_eq_true (lower.mpr short)), ite_eq_left short]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by rw [decide_eq_true_eq, lower]; exact short), ite_eq_right short]
  x86_block mapped
  have upper : (72 : Word).toInt < (r 1).toInt ↔ 72 < n := by
    rw [size, word_signed (by omega), show (72 : Word).toInt = 72 from rfl]
    omega
  by_cases long : 72 < n
  · rw [ite_eq_left (decide_eq_true (upper.mpr long)), ite_eq_left long]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by rw [decide_eq_true_eq, upper]; exact long), ite_eq_right long]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
