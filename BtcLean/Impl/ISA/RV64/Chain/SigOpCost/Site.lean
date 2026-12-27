import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinView
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt

/-!
# The arguments of the functions that count signature operations of a transaction

Both functions get the transaction at A0 and the coin view at A1. They need a coin
for every input, unless the transaction is a coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A call with the stack `S`. -/
structure CostSite {p : Permissions} {H : Heap (Data p)} (V : CoinView p H) (r : Nat → Word)
    (S : Word × Nat) (tx : Tx) (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat))
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 S
  /-- The stack is in use. -/
  taken : H.Owned m S.1 S.2
  /-- The stack is apart from the view. -/
  off : ∀ f ∈ F, Apart f S
  /-- The transaction. -/
  object : TxAt p (r 10) tx m
  /-- The constants for the number of records. -/
  inverses : Inverses p m
  /-- The view. -/
  view : V.holds (r 11) utxos F m
  /-- The coins of the inputs. -/
  found : tx.inputCoins? utxos = some coins
  /-- The number of inputs has 31 bits. -/
  count : tx.body.inputs.val.length < 2 ^ 31
  /-- The scripts of the inputs are not too long. -/
  small : ∀ input ∈ tx.body.inputs.val, input.scriptSig.code.val.length ≤ largeLimit

end BtcLean.Impl.ISA.RV64.Chain
