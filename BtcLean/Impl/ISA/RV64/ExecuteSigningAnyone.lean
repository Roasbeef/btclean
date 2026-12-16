import BtcLean.Impl.ISA.RV64.ExecuteSigningMode

/-!
  # The saved hash type and input bounds

  Checked claims:
  * Bit seven selects the one-input path. Both ends of the new slice are checked.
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

/-- The original four-byte argument still carries bit seven of the hash method. -/
theorem signingAnyone {method : UInt8}
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (kind : readLE m (sp + 272) 4 = method.toBitVec.zeroExtend 64) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 414, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase +
        (if Script.Sighash.anyoneCanPay method.toUInt32 then 426 else 460) ∧
      t.regs 2 = sp ∧ t.regs 5 = method.toBitVec.zeroExtend 64 ∧
      t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  have bit : (method.toBitVec.zeroExtend 64 &&& 128 == 0) =
      !Script.Sighash.anyoneCanPay method.toUInt32 := by
    simp only [Script.Sighash.anyoneCanPay, bne]
    clear kind top
    bv_decide
  rv_block mapped
  simp only [top, kind, bit]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  cases Script.Sighash.anyoneCanPay method.toUInt32 <;>
    exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl⟩

/-- The checked end fits the working capacity and does not precede
the selected index. The capacity word remains available for subtraction. -/
theorem signingAnyoneBounds
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (room : (r 9 + 1).toNat ≤ (readLE m (sp + 96) 8).toNat)
    (ordered : (r 9).toNat < (r 9 + 1).toNat) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 426, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 440 ∧ t.regs 2 = sp ∧
      t.regs 6 = readLE m (sp + 96) 8 ∧ t.regs 9 = r 9 ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  simp only [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using room)]
  rv_block mapped
  rw [ite_eq_right (by simpa using ordered.le)]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
