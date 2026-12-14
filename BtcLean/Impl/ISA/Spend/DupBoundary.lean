import BtcLean.Impl.ISA.Spend.DupFour
import BtcLean.Impl.ISA.Spend.SplitBoundary

/-!
  # OP_DUP on the last of three inputs

  The original three-input caller supplies distinct earlier inputs
  and coins. The selected spent output consists of OP_DUP, and the
  parser checks the selected scriptSig in each example.

  Checked claims:
  * A direct push of the byte one yields acceptance on all four binaries.
  * PUSHDATA4 with 519 zero bytes followed by 0x80 yields rejection
    on all four binaries.
-/

namespace BtcLean.Impl.ISA.Spend.DupBoundary

open SplitBoundary (input tx coin coins)
open DupFixture (FourRuns agree_four)

set_option maxRecDepth 32768

/-- The last input has an empty witness. Its scriptSig payload,
the independent Script check and all four returns agree. -/
def Checked (first : UInt8) (rest : List UInt8) (token : Script.Token) (expected : Bool) : Prop :=
  let sig := first :: rest
  ∃ a : sig.length ≤ 10000,
    Script.Token.read first rest = some (token, []) ∧
    (tx sig a).inputWitness 2 = [] ∧
    Script.castToBool token.data = expected ∧
    Script.scriptCheck .none (coins [118] (by decide)) 2 (tx sig a) = expected ∧
    FourRuns 2 3 sig token.data expected

private theorem check {first : UInt8} {rest : List UInt8} {token : Script.Token}
    {expected : Bool}
    (unlock : Script.Token.read first rest = some (token, []))
    (pos : 0 < token.data.length) (limit : token.data.length ≤ 520)
    (truth : Script.castToBool token.data = expected) :
    Checked first rest token expected := by
  have a := payloadLength unlock limit
  obtain ⟨eq, runs⟩ :=
    agree_four (tx := tx _ a) (coins := coins [118] (by decide)) (i := 2)
      (input := input _ a) (coin := coin [118] (by decide)) (show 3 ≤ 2 ^ 21 by decide)
      rfl rfl rfl rfl rfl unlock pos limit
  rw [eq, truth] at runs
  exact ⟨a, unlock, rfl, truth, eq.trans truth, runs⟩

/-- A direct push of one followed by OP_DUP accepts. -/
theorem accepted : Checked 1 [1] ⟨1, [1]⟩ true :=
  check (by decide) (by decide) (by decide) (by decide)

/-- PUSHDATA4 of a 520-byte negative zero followed by OP_DUP rejects. -/
theorem negativeZero :
    Checked 78 ([8, 2, 0, 0] ++ List.replicate 519 0 ++ [128])
      ⟨78, List.replicate 519 0 ++ [128]⟩ false := by
  exact check (by decide +kernel) (by simp) (by simp) (Script.castToBool_negative_zero 519)

end BtcLean.Impl.ISA.Spend.DupBoundary
