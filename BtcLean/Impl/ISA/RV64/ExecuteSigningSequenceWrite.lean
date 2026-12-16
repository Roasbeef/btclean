import BtcLean.Impl.ISA.RV64.ExecuteSigningSequenceTest

/-!
  # Sequence writes and back edges

  Checked claims:
  * Both writes use a fresh unsigned bound check and the row named by the copied pointer.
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

/-- Both active loops increment their own index and retain the count. -/
theorem signingSequenceInc (none : Bool)
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + (if none then 752 else 700), r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + (if none then 754 else 702) ∧
      t.regs 2 = r 2 ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 + 1 ∧
      t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  cases none <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rv_block mapped 702
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rv_block mapped 754
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both nonselected paths clear only the four sequence bytes and
jump to their increment with the original cursor. -/
theorem signingSequenceWrite (none : Bool)
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    {row slot : Word} (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (fit : (r 6).toNat < (readLE m (sp + 88) 8).toNat)
    (addr : readLE m (sp + 80) 8 + (r 6 <<< 3) = slot)
    (access : DataAccess p.readable slot 8) (active : readLE m slot 8 = row)
    (write : Span p.writable row 96) (align : row.toNat % 8 = 0)
    (safe : DisjointRead row 96 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + (if none then 762 else 710), r, m⟩
      (fun t => t.pc = btcdRV64CalcSignatureHashBase + (if none then 752 else 700) ∧
        t.regs 2 = sp ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧
        t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧ t.mem = storeLE 4 m (row + 88) 0) := by
  cases none <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rv_block mapped
    simp only [top]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by simpa using fit)]
    rv_block mapped
    simp only [top]
    rw [addr, active]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), access,
      Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
    have img := mapped.afterStore 4 0 (safe.storeField 88 4 (by decide))
    rv_block img
    exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
