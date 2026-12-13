import BtcLean.Impl.ISA.RV64.WitnessHeader

/-!
  # RV64 external witness header

  The version zero path and the positive version path have separate
  comparisons for the direct push length.

  Checked claims:
  * The external helper reaches the version store exactly for valid headers.
  * A mismatched header reaches the false exit without a store.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

/-- On an external candidate, the linked code checks both header
bytes and either prepares the version store or returns a mismatch. -/
theorem externalHeader {n : Nat} {op size : UInt8}
    (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (ex : TextAccess p base coreRV64IsWitnessProgram.size)
    (live : Live r regs sp guard) (args : Args r regs)
    (arg : readLE m (regs 10) 8 = data) (access : DataAccess p.readable (regs 10) 8)
    (len : regs 14 = Core.Count.sx (word (n + 29))) (high : n ≤ 42)
    (first : DataAccess p.readable data 1) (next : DataAccess p.readable (data + 1) 1)
    (code : readLE m data 1 = word op.toNat) (push : readLE m (data + 1) 1 = word size.toNat) :
    CheckedArrives p ⟨base + 132, regs, m⟩ (Decision base sp guard r m (header n op size)) := by
  rv_block mapped
  rw [arg, code, len]
  refine ⟨access, first, ?_⟩
  have length := (Core.Count.externalS (n := n) (by omega)).2
  simp only [length]
  simp only [beq_iff_eq, opcodeZero]
  by_cases zero : op = 0
  case pos =>
    rw [ite_eq_left zero]
    rv_block mapped
    rw [push]
    refine ⟨next, ?_⟩
    simp only [bne_iff_ne, ne_eq, direct high size]
    by_cases eq : size.toNat + 2 = n
    · rw [ite_eq_right (not_not.mpr eq)]
      rv_block mapped
      rv_block mapped 194
      simp only [header, zero, true_or, eq, and_self, ↓reduceIte]
      refine ⟨_, .refl, rfl, rfl, rfl, ?_, ?_⟩
      all_goals
        simp (config := { decide := true }) only [Args, Live, put_apply, ↓reduceIte]
        assumption
    · rw [ite_eq_left eq]
      simp only [header, eq, and_false, ↓reduceIte]
      refine ⟨_, .refl, rfl, ?_, .inl rfl⟩
      simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
      exact live
  rw [ite_eq_right zero]
  rv_block mapped
  simp only [decide_eq_true_eq, version]
  by_cases ok : 81 ≤ op.toNat ∧ op.toNat ≤ 96
  case neg =>
    rw [ite_eq_left ok]
    simp only [header, zero, ok, or_self, false_and, ↓reduceIte]
    refine ⟨_, .refl, rfl, ?_, .inr ⟨rfl, rfl⟩⟩
    simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
    exact live
  rw [ite_eq_right (not_not.mpr ok)]
  rv_block mapped
  rw [push]
  refine ⟨next, ?_⟩
  simp only [bne_iff_ne, ne_eq, eq_comm (a := Core.Count.sx (word size.toNat + 2)),
    direct high size]
  by_cases eq : size.toNat + 2 = n
  · rw [ite_eq_right (not_not.mpr eq)]
    rv_block mapped
    simp only [header, zero, ok, false_or, eq, and_self, ↓reduceIte]
    refine ⟨_, .refl, rfl, rfl, ?_, ?_, ?_⟩
    · exact versionValue op ok
    all_goals
      simp (config := { decide := true }) only [Args, Live, put_apply, ↓reduceIte]
      assumption
  · rw [ite_eq_left eq]
    simp only [header, eq, and_false, ↓reduceIte]
    refine ⟨_, .refl, rfl, ?_, .inr ⟨rfl, rfl⟩⟩
    simp (config := { decide := true }) only [Live, put_apply, ↓reduceIte]
    exact live

end BtcLean.Impl.ISA.RV64.Verify.Witness
