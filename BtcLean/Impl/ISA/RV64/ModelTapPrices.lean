import BtcLean.Impl.ISA.RV64.ModelPrices
import BtcLean.Impl.ISA.RV64.TapscriptCalls

/-!
  # The heap for a signature check of a tapscript in the example on RV64

  Checked claims:
  * With services for up to 2^23 bytes, one signature check of a tapscript stays within the
    heap budget for one opcode, for every annex and every leaf.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Script.Sighash (ScriptPathExtension)

variable {annex : Option (List UInt8)}

/-- The longest input of a hash call and of a buffer for a Taproot spend. -/
def longest : Nat := 2 ^ 23

/-- One such call takes no more than its input. -/
theorem longest_fee : arena.strict.charge longest ≤ longest ∧ arena.strict.charge 32 ≤ longest ∧
    longest ≤ 2 ^ 40 := by
  rw [charge_eq, charge_eq]
  decide

/-- One signature check of a tapscript fits in the budget for one opcode. -/
theorem tap_price (ext : ScriptPathExtension) :
    checkCost arena.strict longest ext annex + arena.strict.charge 1 ≤ inner ∧
      arena.strict.charge 24 + checkCost arena.strict longest ext annex +
        arena.strict.charge 9 ≤ inner := by
  have few : (leafChoices 0 0 ext annex).length ≤ 2 := by cases annex <;> simp [leafChoices,
    annexChoice]
  have some_ := Nat.mul_le_mul_left (annexCost arena.strict longest) few
  unfold checkCost buildCost parseCost scriptCost totalCost bodyCost
  generalize annexCost arena.strict longest * (leafChoices 0 0 ext annex).length = more at some_ ⊢
  unfold annexCost at some_
  simp only [charge_eq, inner, longest] at some_ ⊢
  omega

end BtcLean.Impl.ISA.RV64.Model
