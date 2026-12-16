import BtcLean.Impl.ISA.X86.ExecuteCompactStart

/-!
  # The CompactSize thresholds

  Checked claims:
  * The actual unsigned tests select a one, three or five byte write.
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

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

/-- A word no larger than the immediate does not take the unsigned JA branch. -/
theorem compactFits {x y : Word} (le : x.toNat ≤ y.toNat) :
    ¬(!(decide (x.toNat < y.toNat) || x == y)) = true := by
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  rintro ⟨ge, ne⟩
  exact ne (BitVec.eq_of_toNat_eq (le.antisymm (Nat.le_of_not_lt ge)))

/-- The count selects one of the three supported width cases. -/
def compactArm (n : Word) : Word :=
  if n.toNat < 253 then 42 else if n.toNat < 2 ^ 16 then 95 else 154

/-- The two unsigned comparisons branch on the supplied count without
modifying any register or memory. -/
theorem compactTest
    (mapped : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf.size) :
    CheckedArrives p ⟨btcdAMD64WriteVarIntBufBase + 33, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteVarIntBufBase + compactArm (r 7) ∧
      t.regs = r ∧ t.mem = m ∧ t.fsBase = fs) := by
  x86_block mapped
  by_cases small : (r 7).toNat < 253
  · have hit : ¬(!decide ((r 7).toNat < (253 : Word).toNat)) = true := by
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      exact not_not_intro small
    erw [ite_eq_right hit, compactArm, ite_eq_left small]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  have next : (!decide ((r 7).toNat < (253 : Word).toNat)) = true := by
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    exact small
  erw [ite_eq_left next]
  x86_block mapped
  by_cases med : (r 7).toNat < 2 ^ 16
  · have lim : (r 7).toNat ≤ (65535 : Word).toNat := Nat.le_of_lt_succ med
    erw [ite_eq_right (compactFits lim), compactArm, ite_eq_right small, ite_eq_left med]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  have lim : (65535 : Word).toNat < (r 7).toNat := Nat.le_of_not_lt med
  have high := Bool.eq_false_iff.mpr (above lim)
  erw [ite_eq_left ((Bool.not_eq_true' _).mpr high), compactArm,
    ite_eq_right small, ite_eq_right med]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
