import BtcLean.Impl.ISA.Spend.PositiveExample
import BtcLean.Impl.ISA.Spend.ZeroNop

/-!
  # A shared three-input OP_0 OP_NOP example

  The transaction, empty first scriptSig and all-clear flags are those
  of the positive example. Change only the selected spent output's
  locking script. Both btcd fixtures use this same input and coin.

  Checked claims:
  * The selection is input zero of three and has an empty scriptSig.
  * The corresponding coin pays to OP_0 OP_NOP.
  * The existing independent scriptCheck rejects this selected input.
-/

namespace BtcLean.Impl.ISA.Spend.ZeroNopExample

open PositiveExample

/-- The first coin has the same value and provenance as before.
Its locking script is OP_0 OP_NOP. -/
def coin : Coin := ⟨⟨1000, ⟨⟨[0, 97], by decide⟩⟩⟩, ⟨1, false⟩⟩

/-- Only the selected spent output changes. -/
def coins : List Coin := coin :: PositiveExample.coins.tail

/-- The list has one spent output for each of the three inputs. -/
theorem ordered : coins.length = tx.body.inputs.val.length := rfl

/-- The same index selects the nil scriptSig and the new coin. -/
theorem selected : tx.body.inputs.val[index]? = some input ∧ input.scriptSig.code.val = [] ∧
    coins[index]? = some coin := ⟨rfl, rfl, rfl⟩

/-- The selected scriptPubKey has the two bytes OP_0 OP_NOP. -/
theorem pk : coin.output.scriptPubKey.code.val = [0, 97] := rfl

/-- The independent script check rejects input zero. -/
theorem rejected : Script.scriptCheck flags coins index tx = false :=
  scriptCheck_zeroNop flags ordered selected.1 selected.2.2 selected.2.1 pk

/-- The expected error message is fixture data supplied by the
replay, separate from the linked instruction images. -/
def falseText : Array (BitVec 8) :=
  "false stack entry at end of script execution".toUTF8.data.map UInt8.toBitVec

/-- The fixture text has the 44 bytes specified by the error. -/
theorem falseText_size : falseText.size = 44 := by decide +kernel

end BtcLean.Impl.ISA.Spend.ZeroNopExample
