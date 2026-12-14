import BtcLean.Impl.ISA.Spend.PositiveExample
import BtcLean.Impl.ISA.Spend.SavedEmpty

/-!
  # A saved-stack variant of the shared three-input example

  The selected input now supplies OP_1 and spends an empty script.
  The remaining inputs, outpoints and coin amounts stay unchanged.

  Checked claims:
  * Input zero of three supplies the number and selects the matching
    empty locking script.
  * With only P2SH enabled the independent scriptCheck accepts it.
-/

namespace BtcLean.Impl.ISA.Spend.SavedExample

/-- Only the P2SH consensus flag is enabled. -/
def flags : Script.Flags := { PositiveExample.flags with p2sh := true }

/-- Use the original selection of input zero. -/
def index : Nat := PositiveExample.index

/-- The first input now supplies the OP_1 byte. -/
def input : TxIn := { PositiveExample.input with scriptSig := PositiveExample.locking }

/-- Only the first scriptSig changes in the legacy transaction. -/
def tx : Tx :=
  .legacy { PositiveExample.tx.body with
    inputs := ⟨PositiveExample.tx.body.inputs.val.set index input, by decide⟩ } (by decide)

/-- The selected coin now has the empty script. -/
def coin : Coin :=
  { PositiveExample.coin with
    output := { PositiveExample.coin.output with scriptPubKey := PositiveExample.input.scriptSig } }

/-- Only the locking script of coin zero changes in the ordered list. -/
def coins : List Coin := PositiveExample.coins.set index coin

/-- The transaction still contains three inputs. -/
theorem count : tx.body.inputs.val.length = 3 := rfl

/-- Every input has a corresponding coin. -/
theorem ordered : coins.length = tx.body.inputs.val.length := rfl

/-- Input zero selects the input with a numeric unlocking script. -/
theorem selected : tx.body.inputs.val[index]? = some input := rfl

/-- Coin zero supplies the empty locking script. -/
theorem spent : coins[index]? = some coin := rfl

/-- The selected input script is OP_1. -/
theorem sig : input.scriptSig.code.val = [0x51] := rfl

/-- The selected output script is empty. -/
theorem pk : coin.output.scriptPubKey.code.val = [] := rfl

/-- There is no witness for the selected legacy input. -/
theorem emptyWitness : tx.inputWitness index = [] := rfl

/-- The independent scriptCheck accepts the selected spend. -/
theorem accepted : Script.scriptCheck flags coins index tx = true := by
  rw [scriptCheck_savedEmpty flags ordered selected spent sig pk (n := 1)
    (by decide) (by decide) rfl]
  rfl

end BtcLean.Impl.ISA.Spend.SavedExample
