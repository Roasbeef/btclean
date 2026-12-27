import BtcLean.Consensus.BlockReward
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Regs
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Values

/-!
# The rejections of `CheckTxInputs`

The function has four places that reject a transaction. The compiled code has a fifth
one for a fee out of range, but no transaction gets there.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

/-- The rejections. -/
inductive FeeFault where
  /-- An input has no coin. -/
  | missing
  /-- An input spends a coinbase too early. -/
  | immature
  /-- The amounts of the coins are out of range. -/
  | range
  /-- The outputs have more value than the inputs. -/
  | below

/-- The offset of the code that builds the reason. -/
def FeeFault.offset : FeeFault → Word
  | missing => 512#64
  | immature => 1320#64
  | range => 236#64
  | below => 1898#64

/-- What is wrong with the transaction. -/
def FeeFault.Fails (tx : Tx) (utxos : UtxoSet) (height : Nat) : FeeFault → Prop
  | missing => (tx.inputCoins? utxos).isSome = false
  | immature => ¬FirstMature utxos tx height tx.body.inputs.val.length
  | range => ¬firstValue utxos tx tx.body.inputs.val.length ≤ Consensus.maxMoney
  | below => firstValue utxos tx tx.body.inputs.val.length < tx.valueOut

/-- What the code for the reason reads. The message about an early spend shows the height
of the coin at A0. -/
def FeeFault.Reads (p : Permissions) (H : Heap (Data p)) (u : Nat → Word)
    (F : List (Word × Nat)) (heap : Memory) : FeeFault → Prop
  | immature => u 24 = 2147483647#64 ∧ ∃ coin, CoinShown p H F (u 10) (some coin) heap
  | _ => True

/-- The function is in front of the code for this rejection. -/
def FeeRefused (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (tx : Tx) (utxos : UtxoSet) (height : Nat) (F : List (Word × Nat)) (m : Memory)
    (fault : FeeFault) (t : State) : Prop :=
  FeeAt V lib cell r utxos F m fault.offset (2 * (tx.body.inputs.val.length * V.cost))
    (fun u F' heap => fault.Reads p H u F' heap) t ∧ fault.Fails tx utxos height

end BtcLean.Impl.ISA.RV64.Chain
