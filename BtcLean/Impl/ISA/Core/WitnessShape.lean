import BtcLean.Script.Spend.WitnessProgram

/-!
  # The shape of a witness program

  Core decides from the length and the first two bytes whether a script is
  a witness program.

  Checked claims:
  * If the reference function returns nothing, one of Core's tests fails.
-/

namespace BtcLean.Impl.ISA.Core

variable {code : List UInt8}

/-- Why a script is not a witness program. -/
def Misses (n : Nat) (a b : BitVec 8) : Prop :=
  n < 4 ∨ 42 < n ∨ (a ≠ 0 ∧ 15 < (a - 0x51).toNat) ∨ b.toNat + 2 ≠ n

/-- Subtraction as the machine does it. -/
theorem shifted (a : BitVec 8) : a - 0x51 = a + 175#8 := by
  bv_decide

/-- The reference gives a reason. -/
theorem misses (none : Script.witnessProgram? code = none) (two : 1 < code.length) :
    Misses code.length code[0].toBitVec code[1].toBitVec := by
  match code, two with
  | a :: b :: rest, _ =>
    rw [Script.witnessProgram?] at none
    split at none
    · exact nomatch none
    · next fails =>
      change Misses _ a.toBitVec b.toBitVec
      by_contra hit
      simp only [Misses, not_or, not_and, not_lt, ne_eq, not_not] at hit
      obtain ⟨low, high, kind, size⟩ := hit
      have fits : b.toBitVec.toNat = b.toNat := rfl
      refine fails ⟨low, high, ?_, by omega⟩
      · by_cases zero : a = 0
        · exact .inl zero
        · have range := kind fun eq => zero (UInt8.toBitVec_inj.mp eq)
          rw [shifted, BitVec.toNat_add] at range
          have word_ : a.toBitVec.toNat = a.toNat := rfl
          rw [word_, show (175#8).toNat = 175 from rfl] at range
          have := a.toNat_lt
          exact .inr (by omega)

end BtcLean.Impl.ISA.Core
