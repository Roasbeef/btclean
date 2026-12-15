import BtcLean.Impl.ISA.RV64.ExecuteSigningSave
import BtcLean.Script.Sighash.Common

/-!
  # The two RV64 legacy signing branches

  Checked claims:
  * Masking the full signature method identifies SINGLE, including
    when the high bits are set.
  * Only a missing output under SINGLE takes the exceptional path.
    Both branches keep the selected script slice intact.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Script

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {method : UInt8} {i count : Nat}

/-- The instruction mask selects exactly the independent legacy SINGLE base type. -/
theorem signingSingle (method : UInt8) :
    (3 : Word) = (method.toBitVec.zeroExtend 64 &&& 31) ↔
      Sighash.isSingle method.toUInt32 = true := by
  simp only [Sighash.isSingle, Sighash.baseType, beq_iff_eq, ← UInt32.toBitVec_inj,
    UInt32.toBitVec_and, UInt8.toBitVec_toUInt32]
  bv_decide

/-- At offset 70 the actual mask and signed comparison decide
between the constant at +84 and normal processing at +116. -/
theorem signingSelect (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (mode : r 5 = (method.toBitVec.zeroExtend 64 &&& 31))
    (read : DataAccess p.readable (r 14 + 40) 8)
    (outputs : readLE m (r 14 + 40) 8 = word count)
    (index : r 15 = word i) (small : i < 2 ^ 63) (bound : count < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 70, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase +
        (if Sighash.isSingle method.toUInt32 = true ∧ count ≤ i then 84 else 116) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12) := by
  rv_block mapped
  rw [mode]
  by_cases single : Sighash.isSingle method.toUInt32 = true
  · have test := (signingSingle method).mpr single
    rw [← test, ite_eq_right (by decide)]
    rv_block mapped
    refine ⟨read, ?_⟩
    rw [index, outputs, word_signed small, word_signed bound]
    by_cases miss : count ≤ i
    · rw [ite_eq_right (by simp; omega)]
      exact ⟨_, .refl, by rw [ite_eq_left ⟨single, miss⟩]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_left (by simp; omega)]
    exact ⟨_, .refl, by rw [ite_eq_right (fun h => miss h.2)]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have test := mt (signingSingle method).mp single
  rw [ite_eq_left (by simpa using test)]
  exact ⟨_, .refl, by rw [ite_eq_right (fun h => single h.1)]; rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
