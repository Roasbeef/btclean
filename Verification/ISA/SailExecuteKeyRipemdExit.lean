import SailExecuteKeyRipemdSum

/-!
  # Both return models on the same reached state

  The wrapper returns inside one certified interval. Limit
  instruction fetches to that interval before using the common
  Sail return rule. The client keeps its original data policy.

  Checked claims:
  * A return checked in that interval has the same reached state
    in both the ordinary client and Sail.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (permissions)
open PushFixture (ram ordinary)

set_option maxRecDepth 65536

variable {s t : State}

/-- Restricting a return to the certified wrapper preserves the
full checked client result and pairs the final RET with Sail. -/
theorem returnPair {base : Word} {code : Array (BitVec 8)} {fuel : Nat}
    (cert : everyHalfword code 0 fuel = true)
    (ex : TextAccess ram base code.size) (mapped : Text.Mapped base code s.mem)
    (run : Returns (withinText ram base code.size) s (· = t)) :
    Returns permissions s (· = t) ∧ PairedReturn ram base code s (· = t) := by
  refine ⟨?_, paired_return cert ordinary ex mapped run⟩
  obtain ⟨before, after, path, ret, last, same⟩ := run
  have sub := textAllowed base code.size
  exact ⟨before, after, path.mono sub, ret, liftStep sub last, same⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.returnPair

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
