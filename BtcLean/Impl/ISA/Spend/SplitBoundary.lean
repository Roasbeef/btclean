import BtcLean.Impl.ISA.Spend.SplitFour
import BtcLean.Impl.ISA.Spend.PositiveExample
import BtcLean.Script.Interpreter.Properties

/-!
  # Opposite payloads on the two sides of the script boundary

  Place the selected input last in a three-input legacy transaction.
  Only that input spends the variable locking script. The inherited
  item has the opposite truth value to the one pushed by that script.

  Checked claims:
  * A direct push of zero followed by PUSHDATA1 of one accepts.
  * PUSHDATA2 of one followed by PUSHDATA4 of a 520-byte negative
    zero rejects.
  * In each case all four linked returns agree with scriptCheck.
-/

namespace BtcLean.Impl.ISA.Spend.SplitBoundary

open SplitFixture

-- The last payload has 520 bytes.
set_option maxRecDepth 32768

/-- The selected input replaces the empty unlocking slice with the supplied push. -/
def input (sig : List UInt8) (small : sig.length ≤ 10000) : TxIn :=
  { PositiveExample.input with scriptSig := ⟨⟨sig, by omega⟩⟩ }

/-- The selected input comes after the other two synthetic inputs. -/
def tx (sig : List UInt8) (small : sig.length ≤ 10000) : Tx :=
  .legacy ⟨1, ⟨PositiveExample.tx.body.inputs.val.tail ++ [input sig small],
    show 3 < 2 ^ 64 by decide⟩,
    PositiveExample.tx.body.outputs, 0⟩ (by intro h; cases h)

/-- The selected spent output holds the supplied locking push. -/
def coin (pk : List UInt8) (small : pk.length ≤ 10000) : Coin :=
  ⟨⟨1000, ⟨⟨pk, by omega⟩⟩⟩, ⟨1, false⟩⟩

/-- The spent outputs follow the input order, with the selected coin last. -/
def coins (pk : List UInt8) (small : pk.length ≤ 10000) : List Coin :=
  PositiveExample.coins.tail ++ [coin pk small]

/-- The final input has no witness. All four runs and the independent Script
check return the locking item's truth, opposite to the unlocking item's. -/
def Checked (sig pk : List UInt8) (left token : Script.Token) (expected : Bool) : Prop :=
  ∃ (a : sig.length ≤ 10000) (b : pk.length ≤ 10000),
    (tx sig a).inputWitness 2 = [] ∧
    Script.castToBool left.data = !expected ∧ Script.castToBool token.data = expected ∧
    Script.scriptCheck .none (coins pk b) 2 (tx sig a) = expected ∧
    FourRuns 2 3 sig pk left.data token.data expected

private theorem check {first op : UInt8} {rest tail : List UInt8} {left token : Script.Token}
    {expected : Bool}
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (opposite : Script.castToBool left.data = !expected)
    (truth : Script.castToBool token.data = expected) :
    Checked (first :: rest) (op :: tail) left token expected := by
  have a := payloadLength unlock limit
  have b := payloadLength lock bound
  obtain ⟨eq, runs⟩ := agree_four (tx := tx _ a) (coins := coins _ b) (i := 2)
    (input := input _ a) (coin := coin _ b) (show 3 ≤ 2 ^ 21 by decide)
    rfl rfl rfl rfl rfl
    unlock nonempty limit lock pos bound
  rw [eq, truth] at runs
  exact ⟨a, b, rfl, opposite, truth, eq.trans truth, runs⟩

/-- The locking push of one accepts above the inherited zero. -/
theorem accepted :
    Checked [1, 0] [76, 1, 1] ⟨1, [0]⟩ ⟨76, [1]⟩ true :=
  check (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The 520-byte negative zero on top rejects above the inherited one. -/
theorem negativeZero :
    Checked [77, 1, 0, 1] ([78, 8, 2, 0, 0] ++ List.replicate 519 0 ++ [128])
      ⟨77, [1]⟩ ⟨78, List.replicate 519 0 ++ [128]⟩ false := by
  exact check (by decide) (by decide) (by decide) (by decide +kernel)
    (by simp) (by simp) (by decide) (Script.castToBool_negative_zero 519)

end BtcLean.Impl.ISA.Spend.SplitBoundary
