import BtcLean.Impl.ISA.Spend.Constants

/-!
  # The shared three-input OP_1 example

  The four machine entries in Spend.agree_positive refer to a single
  selection from a transaction and an ordered list of coins. Here the
  first scriptSig is empty, the other two each contain OP_0, and the
  first spent output contains OP_1. The outpoints are synthetic. This
  example concerns scriptCheck at index zero only.

  Checked claims:
  * Index zero selects the empty unlocking script from three inputs
    and the OP_1 output from the matching three coins.
  * The transaction has no witness and the flags are all off.
  * The existing independent scriptCheck accepts at that index.
-/

namespace BtcLean.Impl.ISA.Spend.PositiveExample

/-- Every consensus flag is off. -/
def flags : Script.Flags := .none

/-- Select the first input, as in the constructor replay. -/
def index : Nat := 0

/-- The locking script is a single OP_1 byte. -/
def locking : Script := ⟨⟨[0x51], by decide⟩⟩

/-- The first input has a zero-length unlocking script. -/
def input : TxIn := ⟨⟨1, 0⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩

private def other (vout : UInt32) : TxIn :=
  ⟨⟨1, vout⟩, ⟨⟨[0], by decide⟩⟩, 0xffffffff⟩

/-- A witness-free transaction consumes three distinct synthetic
outputs. The other two inputs have nonempty scriptSigs. -/
def tx : Tx :=
  .legacy ⟨1, ⟨[input, other 1, other 2], by decide⟩,
    ⟨[⟨5000, locking⟩], by decide⟩, 0⟩ (by decide)

/-- The selected coin pays 1000 satoshis to OP_1. -/
def coin : Coin := ⟨⟨1000, locking⟩, ⟨1, false⟩⟩

/-- One spent output per input in transaction order. -/
def coins : List Coin :=
  [coin, ⟨⟨2000, locking⟩, ⟨1, false⟩⟩, ⟨⟨3000, locking⟩, ⟨1, false⟩⟩]

/-- The machine input count for this example is three. -/
theorem count : tx.body.inputs.val.length = 3 := rfl

/-- Every input has a corresponding coin. -/
theorem ordered : coins.length = tx.body.inputs.val.length := rfl

/-- Input zero selects the nil scriptSig. -/
theorem selected : tx.body.inputs.val[index]? = some input := rfl

/-- Coin zero is the spent output for the selected input. -/
theorem spent : coins[index]? = some coin := rfl

/-- The selected unlocking script is empty. -/
theorem sig : input.scriptSig.code.val = [] := rfl

/-- The selected locking script consists of OP_1. -/
theorem pk : coin.output.scriptPubKey.code.val = [0x51] := rfl

/-- The selected input has no witness items. -/
theorem emptyWitness : tx.inputWitness index = [] := rfl

/-- The selected input meets the witness condition for OP_1 agreement. -/
theorem allowed : flags.witness = false ∨ (tx.inputWitness index).isEmpty = true := .inl rfl

/-- The independent scriptCheck accepts this selected input. -/
theorem accepted : Script.scriptCheck flags coins index tx = true := by
  rw [scriptCheck_one flags ordered selected spent sig pk]
  rfl

end BtcLean.Impl.ISA.Spend.PositiveExample
