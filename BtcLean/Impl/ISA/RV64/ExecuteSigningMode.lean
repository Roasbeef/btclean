import BtcLean.Impl.ISA.RV64.ExecuteSigningTest

/-!
  # The RV64 base method selects the sequence and output edits

  Checked claims:
  * The stored mode selects the ordinary, NONE or in-range SINGLE path.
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

/-- The mode load and three comparisons select the next edits. -/
theorem signingMode
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    {mode : Word} (field : readLE m (sp + 52) 4 = mode) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 360, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase +
        (if mode = 2 then 376 else if mode = 3 then 392 else 414) ∧
      t.regs 2 = sp ∧ t.regs 6 = mode ∧ t.regs 9 = r 9 ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  simp only [top, field, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  split
  · rename_i le
    have two : mode ≠ 2 := by intro eq; rw [eq] at le; contradiction
    have three : mode ≠ 3 := by intro eq; rw [eq] at le; contradiction
    rv_block mapped
    simp only [BitVec.reduceAdd, ite_self, ite_eq_right two, ite_eq_right three]
    exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl⟩
  rv_block mapped
  simp only [BitVec.reduceAdd, bne_iff_ne]
  by_cases two : mode = 2
  · rw [ite_eq_right (by simp [two]), ite_eq_left two]
    exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_left (Ne.symm two), ite_eq_right two]
  rv_block mapped
  simp only [BitVec.reduceAdd, bne_iff_ne]
  by_cases three : mode = 3
  · rw [ite_eq_right (by simp [three]), ite_eq_left three]
    exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_left (Ne.symm three), ite_eq_right three]
  exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
