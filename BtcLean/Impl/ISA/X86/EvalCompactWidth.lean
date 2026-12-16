import BtcLean.Impl.ISA.X86.EvalCompactSave

/-!
  # CompactSize width of legacy counts and scripts

  The transaction limit rules out the eight-byte payload.
  The first comparison includes 252 and excludes 253.

  Checked claims:
  * The linked comparisons and shift select the single-byte write,
    FD with a 16-bit payload or FE with a 32-bit payload.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Compact

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The writer branches to the single-byte, 16-bit or 32-bit case
at the canonical cutoffs for the entire transaction range. -/
theorem width {n : Nat} (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (count : r 6 = word n) (small : n ≤ 2 ^ 20) :
    CheckedArrives p ⟨base + 30, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if n < 253 then 192 else if n < 65536 then 144 else 67) ∧
      t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 3 = r 3 ∧ t.regs 6 = r 6 ∧
      t.regs 7 = r 7 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have same : (r 6).toNat = n := by rw [count]; exact Nat.mod_eq_of_lt (by omega)
  have below (a : Word) : (decide ((r 6).toNat < a.toNat) || (r 6 == a)) = true ↔
      n ≤ a.toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, same]
    omega
  x86_block code
  by_cases short : n < 253
  · have le : n ≤ (252 : Word).toNat := Nat.le_of_lt_succ short
    erw [ite_eq_left ((below _).mpr le), ite_eq_left short]
    exact ⟨(ex.2 192 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  have gt : ¬n ≤ (252 : Word).toNat := fun h => short (Nat.lt_succ_of_le h)
  erw [ite_eq_right (mt (below _).mp gt)]
  x86_block code
  erw [ite_eq_right short]
  by_cases medium : n < 65536
  · have fits : n ≤ (65535 : Word).toNat := Nat.le_of_lt_succ medium
    erw [ite_eq_left ((below _).mpr fits), ite_eq_left medium]
    exact ⟨(ex.2 144 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  have high : ¬n ≤ (65535 : Word).toNat := fun h => medium (Nat.lt_succ_of_le h)
  erw [ite_eq_right (mt (below _).mp high), ite_eq_right medium]
  x86_block code
  have zero : r 6 >>> 32 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, same, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
    rfl
  rw [zero]
  exact ⟨(ex.2 67 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Compact
