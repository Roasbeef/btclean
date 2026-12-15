import BtcLean.Impl.ISA.RV64.ExecuteSigningCopy

/-!
  # The end of the signing script pass

  Checked claims:
  * The exhausted cursor skips all table reads.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- At the input count, the signed comparison reaches the mode selection. -/
theorem signingTest
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (same : r 10 = r 5) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 242, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 360 ∧ t.regs = r ∧ t.mem = m) := by
  rv_block mapped
  rw [same, ite_eq_left (decide_eq_true (le_refl _))]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
